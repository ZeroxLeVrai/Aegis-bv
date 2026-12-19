// Aegis-bv 0.6.0 — lexer LLVM IR (portage Rust du tokenizer de ll_ast.py).
//
// Pur std, même contrat sémantique que le tokenizer Python (alternation de
// ll_ast._TOK_RE, ordre des branches inclus — quirks compris : `0x10` se
// découpe en `num "0"` + `id "x10"`, hex n'atteignable que pour `+0x…`,
// `!…` toujours avalé par cmt_block). Ce kernel n'est PAS dans le TCB :
// il ne participe jamais à une décision de preuve (le juge reste Lean) ;
// tout échec ou sortie malformée fait retomber ll_ast.tokenize sur le
// tokenizer Python (fail-soft, cf. _tokenize_rust).
//
// I/O : texte LLVM IR sur stdin, tokens sur stdout, un par ligne :
//     kind<TAB>value_échappé<TAB>line
// Échappement de value : `\` → `\\`, `\n` → `\n`, `\t` → `\t`, `\r` → `\r`.
// Toute entrée non gérée octet-octet (non-ASCII hors zones opaques, char
// inconnu, %/#/… seul) → exit(2) sans sortie : l'appelant retombe sur Python.
use std::io::{Read, Write};

fn is_ws(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c)
}

fn is_digit(c: u8) -> bool {
    c.is_ascii_digit()
}

fn is_hex(c: u8) -> bool {
    c.is_ascii_hexdigit()
}

/// Classe `[-\w.$]` (local/global) — ASCII strict ; non-ASCII → ERR côté appelant.
fn is_sym_word(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'-' || c == b'.' || c == b'$'
}

/// Classe `[\w.$]` (attr, id suite) — ASCII strict.
fn is_word(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'.'
}

fn is_id_start(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}

/// Punct regex `<<|>>|[{}()\[\]<>,=*:|]`.
fn is_punct1(c: u8) -> bool {
    matches!(
        c,
        b'{' | b'}' | b'(' | b')' | b'[' | b']' | b'<' | b'>' | b',' | b'=' | b'*' | b':' | b'|'
    )
}

/// Longueur de la séquence UTF-8 commençant par `c` (1 si ASCII).
fn utf8_len(c: u8) -> usize {
    if c < 0x80 {
        1
    } else if c >> 5 == 0b110 {
        2
    } else if c >> 4 == 0b1110 {
        3
    } else if c >> 3 == 0b11110 {
        4
    } else {
        0
    }
}

fn bail() -> ! {
    std::process::exit(2)
}

fn esc(out: &mut Vec<u8>, val: &[u8]) {
    for &b in val {
        match b {
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\t' => out.extend_from_slice(b"\\t"),
            b'\r' => out.extend_from_slice(b"\\r"),
            _ => out.push(b),
        }
    }
}

fn emit(out: &mut Vec<u8>, kind: &str, val: &[u8], line: u64) {
    out.extend_from_slice(kind.as_bytes());
    out.push(b'\t');
    esc(out, val);
    out.push(b'\t');
    out.extend_from_slice(line.to_string().as_bytes());
    out.push(b'\n');
}

fn main() {
    let mut text = Vec::new();
    if std::io::stdin().read_to_end(&mut text).is_err() {
        bail();
    }
    let n = text.len();
    let mut out: Vec<u8> = Vec::with_capacity(n / 2 + 16);
    let mut pos = 0usize;
    let mut line: u64 = 1;

    while pos < n {
        let c = text[pos];

        // ws : \s+ (saut de ligne compté)
        if is_ws(c) {
            let start = pos;
            while pos < n && is_ws(text[pos]) {
                pos += 1;
            }
            line += text[start..pos].iter().filter(|&&b| b == b'\n').count() as u64;
            continue;
        }

        // comment : ;[^\n]*
        if c == b';' {
            while pos < n && text[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }

        // cmt_block : ![^\s,=\[\]{}()<>]* (branche méta inatteignable en
        // Python — cmt_block passe avant et accepte un sur-ensemble ; le
        // `!` seul est un token vide valide)
        if c == b'!' {
            pos += 1;
            while pos < n {
                let b = text[pos];
                if is_ws(b)
                    || matches!(b, b'=' | b'[' | b']' | b'{' | b'}' | b'(' | b')' | b'<' | b'>')
                {
                    break;
                }
                pos += 1;
            }
            continue;
        }

        // local %[-\w.$]+ / global @[-\w.$]+
        if c == b'%' || c == b'@' {
            let start = pos;
            pos += 1;
            let wstart = pos;
            while pos < n && is_sym_word(text[pos]) {
                pos += 1;
            }
            if pos == wstart {
                bail(); // Python : pas de match → ValueError (fallback)
            }
            let kind = if c == b'%' { "local" } else { "global" };
            emit(&mut out, kind, &text[start..pos], line);
            continue;
        }

        // attr \#[\w.$]+
        if c == b'#' {
            let start = pos;
            pos += 1;
            let wstart = pos;
            while pos < n && is_word(text[pos]) {
                pos += 1;
            }
            if pos == wstart {
                bail();
            }
            emit(&mut out, "attr", &text[start..pos], line);
            continue;
        }

        // str : "(?:[^"\\]|\\.)*" — unterminé → ERR (Python : ValueError)
        if c == b'"' {
            let start = pos;
            pos += 1;
            loop {
                if pos >= n {
                    bail();
                }
                let b = text[pos];
                if b == b'"' {
                    pos += 1;
                    break;
                }
                if b == b'\\' {
                    pos += 1;
                    if pos >= n {
                        bail();
                    }
                    let l = utf8_len(text[pos]);
                    if l == 0 || pos + l > n {
                        bail();
                    }
                    pos += l;
                } else {
                    pos += 1;
                }
            }
            emit(&mut out, "str", &text[start..pos], line);
            continue;
        }

        // cstr : c"[^"]*" — si pas de fermeture, retombe sur id (comme Python)
        if c == b'c' && pos + 1 < n && text[pos + 1] == b'"' {
            let start = pos;
            pos += 2;
            let mut closed = false;
            while pos < n {
                if text[pos] == b'"' {
                    pos += 1;
                    closed = true;
                    break;
                }
                pos += 1;
            }
            if closed {
                emit(&mut out, "cstr", &text[start..pos], line);
                continue;
            }
            pos = start; // fallback id sur le 'c'
        }

        // num : -?\d+(?:\.\d+)?(?:e[+-]?\d+)? — le '-' sans chiffre → ERR
        if c == b'-' || is_digit(c) {
            let start = pos;
            if c == b'-' {
                pos += 1;
                if pos >= n || !is_digit(text[pos]) {
                    bail();
                }
            }
            while pos < n && is_digit(text[pos]) {
                pos += 1;
            }
            if pos < n && text[pos] == b'.' && pos + 1 < n && is_digit(text[pos + 1]) {
                pos += 1;
                while pos < n && is_digit(text[pos]) {
                    pos += 1;
                }
            }
            if pos < n && text[pos] == b'e' {
                let e = pos;
                let mut q = pos + 1;
                if q < n && (text[q] == b'+' || text[q] == b'-') {
                    q += 1;
                }
                if q < n && is_digit(text[q]) {
                    while q < n && is_digit(text[q]) {
                        q += 1;
                    }
                    pos = q;
                } else {
                    pos = e; // 'e' seul : hors du num (comme la regex)
                }
            }
            emit(&mut out, "num", &text[start..pos], line);
            continue;
        }

        // hex : [+-]?0x[0-9a-fA-F]+ — seulement pour '+' (le '-0x…' et le
        // '0x…' nus sont mangés par num avant, même comportement que Python)
        if c == b'+' {
            if pos + 3 < n
                && text[pos + 1] == b'0'
                && text[pos + 2] == b'x'
                && is_hex(text[pos + 3])
            {
                let start = pos;
                pos += 3;
                while pos < n && is_hex(text[pos]) {
                    pos += 1;
                }
                emit(&mut out, "hex", &text[start..pos], line);
                continue;
            }
            bail(); // '+' suivi d'autre chose → Python : ValueError
        }

        // id : [A-Za-z_][A-Za-z0-9_.]*
        if is_id_start(c) {
            let start = pos;
            pos += 1;
            while pos < n && is_word(text[pos]) {
                pos += 1;
            }
            emit(&mut out, "id", &text[start..pos], line);
            continue;
        }

        // punct : <<|>>|[{}()\[\]<>,=*:|]
        if (c == b'<' || c == b'>') && pos + 1 < n && text[pos + 1] == c {
            emit(&mut out, "punct", &text[pos..pos + 2], line);
            pos += 2;
            continue;
        }
        if is_punct1(c) {
            emit(&mut out, "punct", &text[pos..pos + 1], line);
            pos += 1;
            continue;
        }

        // Tout le reste (non-ASCII hors zones opaques, '?', '%' seul déjà
        // géré, …) → ERR : Python retombe sur son tokenizer et lève l'erreur
        // exacte (message + ligne).
        bail();
    }

    let mut stdout = std::io::stdout();
    if stdout.write_all(&out).is_err() || stdout.flush().is_err() {
        bail();
    }
}
