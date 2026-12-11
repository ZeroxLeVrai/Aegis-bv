// Aegis-bv Omega — jumeau uarch : backend SSA + mini-MCA (miroir Rust).
// JAMAIS une autorité : le Python de référence re-vérifie et désactive ce
// binaire au moindre écart. Tables et décisions STRICTEMENT identiques.
use std::io::{self, BufRead, Write};

const K:[u32;64]=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,
0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,
0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,
0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,
0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,
0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,
0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,
0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,
0xbef9a3f7,0xc67178f2];
fn sha256(msg:&[u8])->String{
    let mut h:[u32;8]=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,
                       0x9b05688c,0x1f83d9ab,0x5be0cd19];
    let mut d=msg.to_vec(); let bits=(msg.len() as u64).wrapping_mul(8);
    d.push(0x80); while d.len()%64!=56 {d.push(0);} d.extend_from_slice(&bits.to_be_bytes());
    for ch in d.chunks(64){
        let mut w=[0u32;64];
        for i in 0..16 {w[i]=u32::from_be_bytes([ch[4*i],ch[4*i+1],ch[4*i+2],ch[4*i+3]]);}
        for i in 16..64{let a=w[i-15];let b=w[i-2];
            let s0=a.rotate_right(7)^a.rotate_right(18)^(a>>3);
            let s1=b.rotate_right(17)^b.rotate_right(19)^(b>>10);
            w[i]=w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);}
        let (mut a,mut b,mut c,mut dd,mut e,mut f,mut g,mut hh)=
            (h[0],h[1],h[2],h[3],h[4],h[5],h[6],h[7]);
        for i in 0..64{
            let s1=e.rotate_right(6)^e.rotate_right(11)^e.rotate_right(25);
            let ch2=(e&f)^((!e)&g);
            let t1=hh.wrapping_add(s1).wrapping_add(ch2).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0=a.rotate_right(2)^a.rotate_right(13)^a.rotate_right(22);
            let mj=(a&b)^(a&c)^(b&c); let t2=s0.wrapping_add(mj);
            hh=g;g=f;f=e;e=dd.wrapping_add(t1);dd=c;c=b;b=a;a=t1.wrapping_add(t2);}
        h[0]=h[0].wrapping_add(a);h[1]=h[1].wrapping_add(b);h[2]=h[2].wrapping_add(c);
        h[3]=h[3].wrapping_add(dd);h[4]=h[4].wrapping_add(e);h[5]=h[5].wrapping_add(f);
        h[6]=h[6].wrapping_add(g);h[7]=h[7].wrapping_add(hh);}
    let mut s=String::with_capacity(64);
    for v in h.iter(){s.push_str(&format!("{:08x}",v));} s
}
const NCLS:usize=29;
const BASE:[(u32,u32,u32,u32,u32);NCLS]=[
(1,1,0b001111,12,3),(1,1,0b001111,12,3),(1,1,0b001111,12,3),(1,1,0b000110,18,4),
(1,1,0b001111,14,4),(3,1,0b000010,90,4),(3,1,0b000010,110,4),(20,18,0b000010,900,4),
(20,18,0b000010,950,8),(1,1,0b001111,10,3),(1,1,0b001111,12,3),(1,1,0b001111,14,4),
(1,1,0b001111,10,7),(1,1,0b001111,8,3),(1,1,0b001111,6,3),(1,1,0b001111,30,4),
(1,1,0b001111,30,4),(1,1,0b000110,40,4),(1,1,0b001111,45,6),(1,1,0b000110,45,6),
(3,1,0b000011,120,5),(3,1,0b000011,90,4),(1,1,0b110000,60,5),(4,1,0b110000,70,5),
(1,1,0b001111,30,4),(1,1,0b001111,12,4),(1,1,0b001111,12,3),(1,1,0b001111,14,4),
(1,1,0b110000,35,6)];
const OV:&[(usize,usize,u32,u32,u32,u32,u32)]=&[
(1,0,1,1,0b00011111,12,3),(1,1,1,1,0b00011111,12,3),(1,2,1,1,0b00011111,12,3),
(1,3,1,1,0b00100010,18,4),(1,4,1,1,0b00011111,14,4),(1,9,1,1,0b00011111,10,3),
(1,10,1,1,0b00011111,12,3),(1,11,1,1,0b00011111,14,4),(1,12,1,1,0b00011111,10,7),
(1,13,1,1,0b00011111,8,3),(1,14,1,1,0b00011111,6,3),(1,25,1,1,0b00011111,12,4),
(1,26,1,1,0b00011111,12,3),(1,27,1,1,0b00011111,14,4),(1,15,1,1,0b00100011,30,4),
(1,16,1,1,0b00100011,30,4),(1,24,1,1,0b00100011,30,4),(1,17,1,1,0b00100010,40,4),
(1,18,1,1,0b00100011,45,6),(1,19,1,1,0b00100010,45,6),(1,20,3,1,0b00000011,120,5),
(1,21,3,1,0b00100011,90,4),(1,22,1,1,0b11000000,60,5),(1,23,4,1,0b11000000,70,5),
(1,28,1,1,0b11000000,35,6),
(2,0,1,1,0b00001111,12,4),(2,1,1,1,0b00001111,12,4),(2,2,1,1,0b00001111,12,4),
(2,3,1,1,0b00000011,18,4),(2,4,1,1,0b00001111,16,4),(2,5,3,1,0b00000010,80,4),
(2,6,3,1,0b00000010,95,4),(2,7,12,10,0b00000010,600,4),(2,8,13,11,0b00000010,650,8),
(2,9,1,1,0b00001111,10,4),(2,10,1,1,0b00001111,12,4),(2,11,1,1,0b00001111,14,4),
(2,12,1,1,0b00001111,10,4),(2,13,1,1,0b00001111,8,4),(2,14,1,1,0b00001111,6,4),
(2,25,1,1,0b00001111,12,4),(2,26,1,1,0b00001111,12,4),(2,27,1,1,0b00001111,14,4),
(2,15,1,1,0b11110000,26,4),(2,16,1,1,0b11110000,26,4),(2,24,1,1,0b11110000,26,4),
(2,17,1,1,0b11110000,34,4),(2,18,1,1,0b11110000,30,4),(2,19,2,1,0b11110000,40,4),
(2,20,3,1,0b11110000,110,4),(2,21,4,2,0b11110000,95,12),(2,22,1,1,0b00000011,55,4),
(2,23,4,1,0b00000011,65,4),(2,28,1,1,0b00000011,30,4),
(3,0,1,1,0b11,14,4),(3,1,1,1,0b11,14,4),(3,2,1,1,0b11,14,4),
(3,3,1,1,0b01,20,4),(3,4,1,1,0b11,16,4),(3,5,4,2,0b01,120,4),
(3,6,4,2,0b01,130,4),(3,7,34,34,0b01,1400,4),(3,8,34,34,0b01,1450,4),
(3,9,1,1,0b11,12,4),(3,10,1,1,0b11,14,4),(3,11,1,1,0b11,16,4),
(3,12,1,1,0b11,12,4),(3,13,1,1,0b11,10,4),(3,14,1,1,0b11,8,4),
(3,25,1,1,0b11,14,4),(3,26,1,1,0b11,14,4),(3,27,1,1,0b11,16,4),
(3,22,1,1,0b10,70,4),(3,23,3,1,0b10,80,4)];
fn tbl(ai:usize,c:usize)->(u32,u32,u32,u32,u32){
    for &(a,k,l,r,m,e,b) in OV.iter(){ if a==ai&&k==c {return (l,r,m,e,b);} }
    BASE[c]
}
const NPORTS:[usize;4]=[6,8,8,2];
const VBITS:[u32;4]=[256,512,128,0];
fn opid(s:&str)->i32{
    match s{"add"=>0,"sub"=>1,"mul"=>2,"xor"=>3,"and"=>4,"or"=>5,
    "udiv"=>6,"urem"=>7,"mulhu"=>8,"shl"=>9,"ashr"=>10,"lshr"=>11,
    "rotl"=>12,"rotr"=>13,"icmpeq"=>14,"icmpult"=>15,"icmpslt"=>16,
    "select"=>17,"vadd32"=>18,"vsub32"=>19,"vxor128"=>20,"vshl32"=>21,
    "vpshufb"=>22,"vxor256"=>23,"vxor512"=>24,"lut3"=>25,"pmaddwd"=>26,
    "vpmovmskb"=>27,_=>-1}
}
fn is_simd(o:i32)->bool{o>=18}
fn simd_ok(o:i32,w:u32)->bool{
    match o{18|19|21|25=>w==128||w==256||w==512,20=>w==128,23=>w==256,
            24=>w==512,22|26|27=>w==128,_=>false}
}
fn imm_shift(o:i32)->bool{(o>=9&&o<=13)||o==21}
fn arity3(o:i32)->bool{o==17||o==25}
fn arity1(o:i32)->bool{o==27}
fn gpr(ai:usize,p:usize,w:u32)->String{
    let x=[("rcx","cl","cx","ecx"),("rbx","bl","bx","ebx"),("rbp","bpl","bp","ebp"),
    ("rsi","sil","si","esi"),("rdi","dil","di","edi"),("r8","r8b","r8w","r8d"),
    ("r9","r9b","r9w","r9d"),("r10","r10b","r10w","r10d"),("r11","r11b","r11w","r11d"),
    ("r12","r12b","r12w","r12d"),("r13","r13b","r13w","r13d"),("r14","r14b","r14w","r14d")];
    let arm=["x0","x1","x2","x3","x4","x5","x6","x7","x8","x9","x10","x11","x12",
             "x13","x14","x15","x16","x17"];
    let rv=["a0","a1","a2","a3","a4","a5","a6","a7","t0","t1","t2","t3","t4","t5"];
    if ai<=1{ let t=x[p];
        match w{8=>t.1.to_string(),16=>t.2.to_string(),32=>t.3.to_string(),_=>t.0.to_string()} }
    else if ai==2{ if w==32 {format!("w{}",p)} else {arm[p].to_string()} }
    else { rv[p].to_string() }
}
fn vreg(ai:usize,p:usize,w:u32)->String{
    if ai==0{format!("ymm{}",p)} else if ai==1{format!("zmm{}",p)}
    else { if w>=128 {format!("v{}.16b",p)} else {format!("v{}",p)} }
}
fn raw(ai:usize,p:usize)->String{
    if ai<=1{ ["rcx","rbx","rbp","rsi","rdi","r8","r9","r10","r11","r12","r13","r14"][p].to_string() }
    else if ai==2{format!("x{}",p)}
    else {["a0","a1","a2","a3","a4","a5","a6","a7","t0","t1","t2","t3","t4","t5"][p].to_string()}
}
fn vraw(ai:usize,p:usize)->String{
    if ai==0{format!("ymm{}",p)} else if ai==1{format!("zmm{}",p)} else {format!("v{}",p)}
}
fn immf(ai:usize,v:i64)->String{ if ai==2{format!("#{}",v)} else {format!("{}",v)} }
fn hexf(ai:usize,v:u128)->String{ if ai==2{format!("#0x{:x}",v)} else {format!("0x{:x}",v)} }
fn ngpr(ai:usize)->usize{ if ai<=1{12} else if ai==2{18} else {14} }
fn nvreg(ai:usize)->usize{ if ai==0||ai==1{16} else if ai==2{32} else {0} }

struct Mop{cls:usize,dst:i32,srcs:Vec<i32>,txt:String}
struct Out{ok:bool,codes:Vec<String>,cycles:u32,crit:u32,uops:u32,ipc:u32,
           bytes:u32,energy:u32,maxr:u32,spills:u32,busy:Vec<u32>,sha:String}
fn fail(c:&str)->Out{Out{ok:false,codes:vec![c.to_string()],cycles:0,crit:0,uops:0,
    ipc:0,bytes:0,energy:0,maxr:0,spills:0,busy:vec![0;8],sha:String::new()}}

fn process(ai:usize,w:u32,n:usize,consts:&[u128],prog:&[(i32,i64,i64,i64,i64)])->Out{
    let vec=w>=128; let vb=VBITS[ai];
    let lanes:usize= if vec { if vb==0 {0} else {(((w+vb-1)/vb) as usize).max(1)} } else {1};
    if vec&&lanes==0 {return fail("width_unsupported_by_arch");}
    for &(o,a,b,c,_) in prog.iter(){
        if o<0 {return fail("op_unknown");}
        if is_simd(o){ if !vec||!simd_ok(o,w){return fail("op_unsupported_by_arch");} }
        else if vec {return fail("op_unsupported_by_arch");}
        if (o==6||o==7)&&w<32 {return fail("op_unsupported_at_width");}
        if o==8&&(w<32||vec){return fail("op_unsupported_at_width");}
        let _=(a,b,c);
    }
    let nb=n+consts.len(); let m=prog.len();
    if m==0 {return fail("prog_empty");}
    let mask:u128= if ai<=1 {0} else if ai==2 {if w<32 {(1u128<<w)-1} else {0}}
                   else {if w<64 {(1u128<<w)-1} else {0}};
    let reads0:Vec<Vec<usize>>=prog.iter().map(|&(o,a,b,c,_)|{
        if imm_shift(o){vec![a as usize]}
        else if arity3(o){vec![a as usize,b as usize,c as usize]}
        else if arity1(o){vec![a as usize]}
        else {vec![a as usize,b as usize]}}).collect();
    let mut uses=vec![0i32;nb+m+1];
    for rs in reads0.iter(){for &v in rs.iter(){uses[v]+=1;}}
    let fin=nb+m-1; uses[fin]+=1;
    let amt_of=|i:usize|->u32{ let p=prog[i]; let idx=p.2 as i64-n as i64;
        if idx<0||idx as usize>=consts.len(){0}
        else { let v=consts[idx as usize]; if p.0==21 {(v&31) as u32} else {(v&(w as u128-1)) as u32} } };
    let mut fuse=vec![-1i32;m];
    if !vec&&(w==32||w==64){
        for i in 0..m{ if prog[i].0!=9 {continue;}
            let a=amt_of(i); if a<1||a>3 {continue;}
            let d=nb+i; if uses[d]!=1 {continue;}
            for j in i+1..m{ if reads0[j].contains(&d){
                if prog[j].0==0&&reads0[j][0]!=reads0[j][1]{fuse[i]=j as i32;} break;} } } }
    let mut reads=reads0.clone();
    for i in 0..m{ if fuse[i]>=0{ let j=fuse[i] as usize; let d=nb+i;
        let a=prog[i].1 as usize;
        reads[j]=reads0[j].iter().map(|&v| if v==d {a} else {v}).collect();
        uses[d]=0; uses[a]+=1; } }
    let mut last=vec![-1i32;nb+m+1];
    for k in 0..m{ if fuse[k]>=0{continue;} for &v in reads[k].iter(){ if last[v]<k as i32{last[v]=k as i32;} } }
    last[fin]=m as i32;
    let mut mops:Vec<Mop>=Vec::new();
    let mut loc:Vec<Vec<i32>>=vec![Vec::new();nb+m+1];
    let mut slot:Vec<i32>=vec![-1;nb+m+1];
    let mut fs:Vec<i32>=(0..ngpr(ai) as i32).collect();
    let nvec=nvreg(ai)-if ai==2 {1} else {0};
    let mut fv:Vec<i32>=(0..nvec as i32).map(|k|100+k).collect();
    let mut nslots=0i32; let mut spills=0u32; let mut maxr=0u32;
    let rn=|p:i32|->String{ if p>=100 {vraw(ai,(p-100) as usize)} else {raw(ai,p as usize)} };
    macro_rules! pool { () => { if vec {&mut fv} else {&mut fs} } }
    macro_rules! emit { ($c:expr,$d:expr,$s:expr,$t:expr) => {
        mops.push(Mop{cls:$c,dst:$d,srcs:$s,txt:$t}); } }
    fn spill_txt(ai:usize,store:bool,_reg:i32,off:i32,name:String)->String{
        if ai<=1{ if store {format!("mov qword ptr [rsp + {}], {}",off,name)}
                  else {format!("mov {}, qword ptr [rsp + {}]",name,off)} }
        else if ai==2{ if store {format!("str {}, [sp, #{}]",name,off)}
                       else {format!("ldr {}, [sp, #{}]",name,off)} }
        else { if store {format!("sd {}, {}(sp)",name,off)}
               else {format!("ld {}, {}(sp)",name,off)} }
    }
    // release / take / spill : closures inline via macro (emprunts disjoints)
    macro_rules! release { ($v:expr) => {{ let regs=loc[$v].clone(); loc[$v].clear();
        for r in regs{ let p=pool!(); p.push(r); p.sort(); } }} }
    macro_rules! take { ($cnt:expr) => {{ let p=pool!();
        if p.len()>=$cnt { let mut g=Vec::new(); for _ in 0..$cnt {g.push(p.remove(0));} Some(g) }
        else {None} }} }
    macro_rules! spill_one { ($avoid:expr) => {{
        let mut best:i32=-1; let mut bk:(i32,i32)=(0,0); let av:&Vec<usize>=$avoid;
        for v in 0..loc.len(){ if loc[v].is_empty(){continue;}
            if av.contains(&v){continue;}
            if (loc[v][0]>=100)!=vec {continue;}
            let k=(-last[v],v as i32);
            if best<0||k<bk {best=v as i32;bk=k;} }
        if best<0 {false} else { let v=best as usize; let regs=loc[v].clone();
            let off=nslots*8; nslots+=1; slot[v]=off;
            for r in regs{ let nm=if r>=100 {vraw(ai,(r-100) as usize)} else {gpr(ai,r as usize,64)};
                emit!(22,-1,vec![r],spill_txt(ai,true,r,off,nm)); }
            release!(v); spills+=1; true } }} }
    macro_rules! alloc { ($v:expr,$cnt:expr,$av:expr) => {{
        let mut got=take!($cnt);
        while got.is_none(){ let mut av=$av.clone(); av.push($v);
            if !spill_one!(&av) {return fail("register_pool_exhausted");}
            got=take!($cnt); }
        let g=got.unwrap(); loc[$v]=g.clone();
        let live=loc.iter().filter(|x|!x.is_empty()).count() as u32;
        if live>maxr{maxr=live;} g }} }
    let sn=|loc:&Vec<Vec<i32>>,v:usize,lane:usize|->String{
        let regs=&loc[v]; let p=regs[if lane<regs.len(){lane}else{0}];
        if vec {vreg(ai,(p-100) as usize,w)} else {gpr(ai,p as usize,w)} };
    // entrées ABI : matérialisation LAZY dans la boucle des opérandes
    // (miroir exact de _ensure() côté Python — parité natif/référence).
    let argnm=|v:usize|->&'static str{
        if ai<=1{if v==0{"rdi"}else{"rsi"}}
        else if ai==2{if v==0{"x0"}else{"x1"}}
        else {if v==0{"a0"}else{"a1"}}};
    let mut _cur=0usize;
    for i in 0..m{
        if fuse[i]>=0 {continue;}
        _cur=i;
        let (o,r1,r2,r3,_im)=prog[i];
        let need=reads[i].clone();
        // matérialisation des opérandes
        for &v in need.iter(){
            if !loc[v].is_empty(){continue;}
            if slot[v]>=0{ let g=alloc!(v,lanes,need);
                for r in g{ let nm=if r>=100{vraw(ai,(r-100) as usize)}else{gpr(ai,r as usize,64)};
                    emit!(23,r,vec![],spill_txt(ai,false,r,slot[v],nm)); }
                slot[v]=-1; continue; }
            if v<n {
                if !vec {
                    let nm=argnm(v as usize); let p=pool!(); let mut found=-1i32;
                    for &k in p.iter(){ if rn(k)==nm {found=k;break;} }
                    if found<0 {return fail("abi_register_unavailable");}
                    p.retain(|&k|k!=found); loc[v]=vec![found]; continue; }
                let g=alloc!(v,lanes,need);
                for r in g{ let anm=argnm(v as usize);
                    let txt=if ai<=1{format!("vmovq xmm{}, {}", (r-100) as usize, anm)}
                            else {format!("fmov {}, {}", vraw(ai,(r-100) as usize), anm)};
                    emit!(13,r,vec![],txt); }
                continue; }
            if v<nb { let val=consts[v-n]&((1u128<<w)-1); let g=alloc!(v,lanes,need);
                for (lane,&r) in g.iter().enumerate(){
                    if vec{ let piece=(val>>((vb as usize*lane) as u32))&((1u128<<vb)-1);
                        emit!(28,r,vec![],format!("{} {}, {}",
                            if ai<=1{"vmovdqa"}else{"ldr"},rn(r),hexf(ai,piece))); }
                    else{ emit!(12,r,vec![],format!("{} {}, {}",
                            if ai==3{"li"}else{"mov"},gpr(ai,r as usize,w),immf(ai,val as i64))); } }
                continue; }
            return fail("value_not_defined");
        }
        let d=alloc!(nb+i,lanes,need);
        let dd=if vec{vreg(ai,(d[0]-100) as usize,w)}else{gpr(ai,d[0] as usize,w)};
        // r1 peut être la dest d'un shift fusionné (loc vide) : ne pas
        // déréférencer sn() sur le chemin de fusion add (parité avec Python).
        let fused_here=!vec&&o==0&&fuse.iter().any(|&j|j==i as i32);
        let a=if fused_here{String::new()}else{sn(&loc,r1 as usize,0)};
        let amt=if imm_shift(o){amt_of(i)}else{0};
        if !vec{
            if (o==1||o==3)&&r1==r2{
                let mn=if ai==2{"eor"}else{"xor"};
                if ai<=1{ emit!(14,d[0],vec![],format!("{} {}, {}",mn,dd,dd)); }
                else{ emit!(14,d[0],vec![],format!("{} {}, {}, {}",mn,dd,a,a)); }
            } else if fuse.iter().any(|&j|j==i as i32)&&o==0{
                let k=fuse.iter().position(|&j|j==i as i32).unwrap();
                let sv=prog[k].1 as usize; let kk=amt_of(k);
                let fd=nb+k; let other=if r1 as usize==fd {r2 as usize} else {r1 as usize};
                let bs=sn(&loc,sv,0); let bo=sn(&loc,other,0);
                let srcs=vec![loc[sv][0],loc[other][0]];
                if ai<=1{ emit!(4,d[0],srcs,format!("lea {}, [{} + {}*{}]",
                        gpr(ai,d[0] as usize,64),gpr(ai,loc[sv][0] as usize,64),
                        gpr(ai,loc[other][0] as usize,64),1i64<<kk)); }
                else if ai==2{ emit!(4,d[0],srcs,format!("add {}, {}, {}, lsl #{}",dd,bo,bs,kk)); }
                else { emit!(4,d[0],srcs,format!("sh{}add {}, {}, {}",kk,dd,bs,bo)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o<=5&&o!=2{
                let b=sn(&loc,r2 as usize,0);
                let cls=if o==0{0}else if o==1{1}else{2};
                let mn=match (ai,o){(2,3)=>"eor",(2,5)=>"orr",(_,0)=>"add",(_,1)=>"sub",
                                    (_,3)=>"xor",(_,4)=>"and",_=>"or"};
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(13,d[0],vec![srcs[0]],format!("mov {}, {}",dd,a));
                    emit!(cls,d[0],srcs,format!("{} {}, {}",mn,dd,b)); }
                else { emit!(cls,d[0],srcs,format!("{} {}, {}, {}",mn,dd,a,b)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o==2{
                let b=sn(&loc,r2 as usize,0);
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(13,d[0],vec![srcs[0]],format!("mov {}, {}",dd,a));
                    emit!(5,d[0],srcs,format!("imul {}, {}",dd,b)); }
                else { emit!(5,d[0],srcs,format!("mul {}, {}, {}",dd,a,b)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o==8{
                let b=sn(&loc,r2 as usize,0);
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(6,d[0],srcs,format!("mulx {}, {}, {}",
                    gpr(ai,d[0] as usize,64),gpr(ai,loc[r1 as usize][0] as usize,64),
                    gpr(ai,loc[r2 as usize][0] as usize,64))); }
                else if ai==2{ emit!(6,d[0],srcs,format!("umulh {}, {}, {}",dd,a,b)); }
                else { emit!(6,d[0],srcs,format!("mulhu {}, {}, {}",dd,a,b));
                    if w==32{ emit!(3,d[0],vec![d[0]],format!("srli {}, {}, 32",dd,dd)); } }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o==6||o==7{
                let b=sn(&loc,r2 as usize,0); let cls=if o==6{7}else{8};
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(cls,d[0],srcs,format!("div {}",dd)); }
                else if ai==2{ emit!(cls,d[0],srcs,format!("udiv {}, {}, {}",dd,a,b));
                    if o==7{ emit!(8,d[0],vec![d[0],loc[r2 as usize][0]],
                        format!("msub {}, {}, {}, {}",dd,dd,b,a)); } }
                else { emit!(cls,d[0],srcs,format!("{} {}, {}, {}",
                    if o==6{"divu"}else{"remu"},dd,a,b)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else if o>=9&&o<=13{
                let src=loc[r1 as usize][0];
                let narrow=(ai==2&&w<32)||(ai==3&&w<64);
                let rot=o==12||o==13;
                if rot&&(narrow||ai==3){
                    let k=if o==12{amt}else{(w-amt)%w};
                    if k==0{ emit!(13,d[0],vec![src],format!("{} {}, {}",
                            if ai==3{"mv"}else{"mov"},dd,a));
                        if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));} }
                    else{ let ml=if ai==3{"slli"}else{"lsl"}; let mr=if ai==3{"srli"}else{"lsr"};
                        emit!(3,d[0],vec![src],format!("{} {}, {}, {}",ml,dd,a,immf(ai,k as i64)));
                        emit!(3,d[0],vec![src],format!("{} {}, {}, {}",mr,dd,a,immf(ai,(w-k) as i64)));
                        emit!(2,d[0],vec![d[0]],format!("{} {}, {}, {}",
                            if ai==3{"or"}else{"orr"},dd,dd,dd));
                        if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));} }
                } else if o==10&&narrow{
                    let pad=(if ai==2{32}else{64})-w;
                    emit!(3,d[0],vec![src],format!("{} {}, {}, {}",
                        if ai==2{"sbfiz"}else{"slli"},dd,a,immf(ai,pad as i64)));
                    emit!(3,d[0],vec![d[0]],format!("{} {}, {}, {}",
                        if ai==2{"asr"}else{"srai"},dd,dd,immf(ai,(pad+amt) as i64)));
                    if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));}
                } else if ai<=1{
                    let mn=match o{9=>"shl",11=>"shr",10=>"sar",12=>"rol",_=>"ror"};
                    emit!(13,d[0],vec![src],format!("mov {}, {}",dd,a));
                    emit!(3,d[0],vec![src],format!("{} {}, {}",mn,dd,amt));
                } else if ai==2{
                    let mn=match o{9=>"lsl",11=>"lsr",10=>"asr",_=>"ror"};
                    let val=if o==13{(w-amt)%w}else{amt};
                    emit!(3,d[0],vec![src],format!("{} {}, {}, #{}",mn,dd,a,val));
                    if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));}
                } else {
                    let mn=match o{9=>"slli",11=>"srli",10=>"srai",12=>"slli",_=>"srli"};
                    emit!(3,d[0],vec![src],format!("{} {}, {}, {}",mn,dd,a,amt));
                    if mask!=0{emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask)));}
                }
            } else if o>=14&&o<=16{
                let b=sn(&loc,r2 as usize,0);
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0]];
                if ai<=1{ emit!(9,-1,srcs,format!("cmp {}, {}",a,b));
                    let cc=match o{14=>"e",15=>"b",_=>"l"};
                    emit!(10,d[0],vec![],format!("set{} {}",cc,gpr(ai,d[0] as usize,8))); }
                else if ai==2{ emit!(9,-1,srcs,format!("cmp {}, {}",a,b));
                    let cc=match o{14=>"eq",15=>"lo",_=>"lt"};
                    emit!(10,d[0],vec![],format!("cset {}, {}",dd,cc)); }
                else if o==14{ emit!(2,d[0],srcs,format!("xor {}, {}, {}",dd,a,b));
                    emit!(25,d[0],vec![d[0]],format!("seqz {}, {}",dd,dd)); }
                else { emit!(10,d[0],srcs,format!("{} {}, {}, {}",
                    if o==15{"sltu"}else{"slt"},dd,a,b)); }
            } else if o==17{
                let b=sn(&loc,r2 as usize,0); let c=sn(&loc,r3 as usize,0);
                let srcs=vec![loc[r1 as usize][0],loc[r2 as usize][0],loc[r3 as usize][0]];
                if ai<=1{ emit!(9,-1,vec![loc[r1 as usize][0]],format!("test {}, {}",a,a));
                    emit!(11,d[0],srcs.clone(),format!("cmovne {}, {}",dd,b));
                    emit!(11,d[0],srcs,format!("cmove {}, {}",dd,c)); }
                else if ai==2{ emit!(9,-1,vec![loc[r1 as usize][0]],format!("cmp {}, #0",a));
                    emit!(11,d[0],srcs,format!("csel {}, {}, {}, ne",dd,b,c)); }
                else { emit!(25,d[0],vec![loc[r1 as usize][0]],format!("snez {}, {}",dd,a));
                    emit!(26,d[0],vec![d[0]],format!("neg {}, {}",dd,dd));
                    emit!(2,d[0],vec![d[0],loc[r2 as usize][0]],format!("and {}, {}, {}",dd,dd,b));
                    emit!(27,d[0],vec![d[0],loc[r3 as usize][0]],format!("andn {}, {}, {}",dd,dd,c)); }
                if mask!=0{ emit!(2,d[0],vec![d[0]],format!("and {}, {}, {}",dd,dd,hexf(ai,mask))); }
            } else { return fail("op_unsupported_by_arch"); }
        } else {
            for lane in 0..lanes{
                let dl=vreg(ai,(d[lane]-100) as usize,w);
                let al=sn(&loc,r1 as usize,lane);
                let p1=loc[r1 as usize][lane];
                if o==18||o==19{
                    let bl=sn(&loc,r2 as usize,lane); let p2=loc[r2 as usize][lane];
                    if ai<=1{ emit!(15,d[lane],vec![p1,p2],format!("{} {}, {}, {}",
                        if o==18{"vpaddd"}else{"vpsubd"},dl,al,bl)); }
                    else{ emit!(15,d[lane],vec![p1,p2],format!("{} {}.4s, {}.4s, {}.4s",
                        if o==18{"add"}else{"sub"},dl,al,bl)); }
                } else if o==20||o==23||o==24{
                    let bl=sn(&loc,r2 as usize,lane); let p2=loc[r2 as usize][lane];
                    if ai<=1{ emit!(16,d[lane],vec![p1,p2],format!("vpxor {}, {}, {}",dl,al,bl)); }
                    else{ emit!(16,d[lane],vec![p1,p2],format!("eor {}.16b, {}.16b, {}.16b",dl,al,bl)); }
                } else if o==21{
                    if ai<=1{ emit!(17,d[lane],vec![p1],format!("vpslld {}, {}, {}",dl,al,amt)); }
                    else{ emit!(17,d[lane],vec![p1],format!("shl {}.4s, {}.4s, #{}",dl,al,amt)); }
                } else if o==22{
                    let bl=sn(&loc,r2 as usize,lane); let p2=loc[r2 as usize][lane];
                    if ai<=1{ emit!(19,d[lane],vec![p1,p2],format!("vpshufb {}, {}, {}",dl,al,bl)); }
                    else{ emit!(19,d[lane],vec![p1,p2],format!("tbl {}.16b, {{{}.16b}}, {}.16b",dl,al,bl)); }
                } else if o==26{
                    let bl=sn(&loc,r2 as usize,lane); let p2=loc[r2 as usize][lane];
                    if ai<=1{ emit!(20,d[lane],vec![p1,p2],format!("vpmaddwd {}, {}, {}",dl,al,bl)); }
                    else{ emit!(20,d[lane],vec![p1,p2],format!("smull {}.4s, {}.4h, {}.4h",dl,al,bl));
                        emit!(20,d[lane],vec![d[lane],p1,p2],format!("smlal2 {}.4s, {}.8h, {}.8h",dl,al,bl)); }
                } else if o==27{
                    if ai<=1{ emit!(21,d[lane],vec![p1],format!("vpmovmskb {}, {}",dl,al)); }
                    else{ emit!(21,d[lane],vec![p1],format!("shrn {}.8b, {}.8h, #7",dl,al));
                        emit!(21,d[lane],vec![d[lane]],format!("uzp1 {}.16b, {}.16b, {}.16b",dl,dl,dl));
                        emit!(21,d[lane],vec![d[lane]],format!("umov w0, {}.d[0]",dl)); }
                } else if o==25{
                    let bl=sn(&loc,r2 as usize,lane); let cl=sn(&loc,r3 as usize,lane);
                    let p2=loc[r2 as usize][lane]; let p3=loc[r3 as usize][lane];
                    let iv=prog[i].4 as u32;
                    if ai<=1{ emit!(18,d[lane],vec![p1,p2,p3],
                        format!("vpternlogd {}, {}, {}, {}",dl,al,bl,hexf(ai,iv as u128))); }
                    else if iv==0x96{ emit!(18,d[lane],vec![p1,p2,p3],
                        format!("eor3 {}.16b, {}.16b, {}.16b, {}.16b",dl,al,bl,cl)); }
                    else if iv==0xCA{ emit!(18,d[lane],vec![p1,p2,p3],
                        format!("bsl {}.16b, {}.16b, {}.16b, {}.16b",dl,dl,al,bl)); }
                    else{ let mut first=true;
                        for k in 0..8u32{ if (iv>>k)&1==0 {continue;}
                            let mut parts:Vec<(String,i32)>=Vec::new();
                            for (s,p,bit) in [(al.clone(),p1,(k>>2)&1),(bl.clone(),p2,(k>>1)&1),(cl.clone(),p3,k&1)]{
                                if bit==1 {parts.push((s,p));}
                                else{ let scratch=131; let tmp=vreg(ai,31,w);
                                    emit!(24,scratch,vec![p],format!("not {}, {}",tmp,s));
                                    parts.push((tmp,scratch)); } }
                            emit!(16,d[lane],vec![parts[0].1,parts[1].1],
                                format!("and {}.16b, {}.16b, {}.16b",dl,parts[0].0,parts[1].0));
                            emit!(16,d[lane],vec![d[lane],parts[2].1],
                                format!("and {}.16b, {}.16b, {}.16b",dl,dl,parts[2].0));
                            if !first{ emit!(16,d[lane],vec![d[lane]],
                                format!("orr {}.16b, {}.16b, {}.16b",dl,dl,dl)); }
                            first=false; }
                        if first{ emit!(14,d[lane],vec![],format!("eor {}.16b, {}.16b, {}.16b",dl,dl,dl)); } }
                } else { return fail("op_unsupported_by_arch"); }
            }
        }
        for &v in reads[i].iter(){
            if last[v]==i as i32 { release!(v); }
        }
    }
    let sched=|ports:bool|->(u32,Vec<u32>){
        let np=NPORTS[ai]; let mut free=vec![0u32;np]; let mut busy=vec![0u32;np];
        let mut fin:Vec<(i32,u32)>=Vec::new(); let mut total=0u32;
        for mo in mops.iter(){
            let (lat,rt,mask,_,_)=tbl(ai,mo.cls);
            let mut ready=0u32;
            for &s in mo.srcs.iter(){ for &(p,c) in fin.iter(){ if p==s&&c>ready{ready=c;} } }
            let ps:Vec<usize>=(0..np).filter(|&p|(mask>>p)&1!=0).collect();
            let ps=if ps.is_empty(){vec![0usize]}else{ps};
            let mut t=ready;
            if ports{ loop{ let av:Vec<usize>=ps.iter().cloned().filter(|&p|free[p]<=t).collect();
                    if !av.is_empty(){ let p=av[0]; free[p]=t+rt; busy[p]+=rt; break; }
                    t=ps.iter().map(|&p|free[p]).min().unwrap(); } }
            let done=t+lat;
            if mo.dst>=0{ fin.retain(|&(p,_)|p!=mo.dst); fin.push((mo.dst,done)); }
            if done>total{total=done;}
        }
        (total,busy)
    };
    let (cycles,busy)=sched(true); let (crit,_)=sched(false);
    let uops=mops.len() as u32;
    let energy:u32=mops.iter().map(|mo|tbl(ai,mo.cls).3).sum();
    let bytes:u32=mops.iter().map(|mo|tbl(ai,mo.cls).4).sum();
    let text=mops.iter().map(|mo|mo.txt.clone()).collect::<Vec<String>>().join("\n");
    let mut bz=vec![0u32;8]; for k in 0..busy.len().min(8){bz[k]=busy[k];}
    Out{ok:true,codes:Vec::new(),cycles,crit,uops,
        ipc:if cycles>0{uops*1000/cycles}else{0},bytes,energy,
        maxr:maxr,spills,busy:bz,sha:sha256(text.as_bytes())}
}

fn line_out(o:&Out)->String{
    let codes=if o.codes.is_empty(){"-".to_string()}else{o.codes.join(",")};
    let busy=o.busy.iter().map(|v|v.to_string()).collect::<Vec<String>>().join(",");
    format!("R\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        if o.ok{1}else{0},codes,o.cycles,o.crit,o.uops,o.ipc,o.bytes,o.energy,
        o.maxr,o.spills,busy,if o.sha.is_empty(){"-"}else{&o.sha})
}
fn handle(l:&str)->String{
    let f:Vec<&str>=l.split('\t').collect();
    if f.len()!=6||f[0]!="V"{return line_out(&fail("request_invalid"));}
    let ai:usize=match f[1].parse(){Ok(v)=>v,Err(_)=>return line_out(&fail("arch_unknown"))};
    if ai>3{return line_out(&fail("arch_unknown"));}
    let w:u32=match f[2].parse(){Ok(v)=>v,Err(_)=>return line_out(&fail("width_invalid"))};
    if ![8u32,16,32,64,128,256,512].contains(&w){return line_out(&fail("width_invalid"));}
    let n:usize=match f[3].parse(){Ok(v)=>v,Err(_)=>return line_out(&fail("n_inputs_range"))};
    if n<1||n>2{return line_out(&fail("n_inputs_range"));}
    let mut cs:Vec<u128>=Vec::new();
    if f[4]!="-"&&!f[4].is_empty(){ for t in f[4].split(','){
        match t.parse::<u128>(){Ok(v)=>cs.push(v),Err(_)=>{return line_out(&fail("const_type"));}} } }
    let mut pr:Vec<(i32,i64,i64,i64,i64)>=Vec::new();
    if f[5]=="-"||f[5].is_empty(){return line_out(&fail("prog_empty"));}
    for part in f[5].split(';'){ if part.is_empty(){continue;}
        let (nm,rest)=match part.split_once(':'){Some(x)=>x,None=>return line_out(&fail("inst_arity"))};
        let fl:Vec<&str>=rest.split(',').collect();
        if fl.len()!=4{return line_out(&fail("inst_arity"));}
        let o=opid(nm);
        let mut v=[0i64;4];
        for k in 0..4{ v[k]=match fl[k].parse::<i64>(){Ok(x)=>x,Err(_)=>return line_out(&fail("reg_type"))}; }
        pr.push((o,v[0],v[1],v[2],v[3])); }
    line_out(&process(ai,w,n,&cs,&pr))
}
fn main(){
    let stdin=io::stdin(); let stdout=io::stdout(); let mut out=stdout.lock();
    let mut lines=stdin.lock().lines();
    while let Some(Ok(l))=lines.next(){
        let l=l.trim_end_matches('\r').to_string();
        if l.is_empty(){continue;}
        if l=="Q"{break;}
        if l=="P"{let _=writeln!(out,"PONG");let _=out.flush();continue;}
        let h:Vec<&str>=l.split('\t').collect();
        if h[0]=="B"&&h.len()==2{
            let cnt:usize=h[1].parse().unwrap_or(0);
            let mut jobs:Vec<String>=Vec::with_capacity(cnt);
            for _ in 0..cnt{ match lines.next(){Some(Ok(x))=>jobs.push(x),_=>break} }
            let res:Vec<String>=if jobs.len()>1{
                let nt=std::thread::available_parallelism().map(|v|v.get()).unwrap_or(1)
                        .min(jobs.len()).min(16);
                let chunk=(jobs.len()+nt-1)/nt; let mut acc:Vec<Vec<String>>=Vec::new();
                std::thread::scope(|sc|{ let mut hs=Vec::new();
                    for part in jobs.chunks(chunk.max(1)){
                        hs.push(sc.spawn(move||part.iter().map(|j|handle(j)).collect::<Vec<String>>())); }
                    for x in hs{acc.push(x.join().unwrap_or_default());} });
                acc.into_iter().flatten().collect()
            } else { jobs.iter().map(|j|handle(j)).collect() };
            for r in res{let _=writeln!(out,"{}",r);} let _=out.flush(); continue;
        }
        let _=writeln!(out,"{}",handle(&l)); let _=out.flush();
    }
}
