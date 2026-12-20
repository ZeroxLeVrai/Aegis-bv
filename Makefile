all: aegis_arc

kernels_opt.c: kernels.c
	aegis-bv --compile-c kernels.c -o kernels_opt.c --emit-pcc proofs.json --profile balanced

aegis_arc: main.c kernels_opt.c
	gcc -O3 -march=native -fopenmp main.c kernels_opt.c -o aegis_arc

bench: aegis_arc
	./aegis_arc --bench

clean:
	rm -f aegis_arc kernels_opt.c proofs.json

.PHONY: all bench clean
