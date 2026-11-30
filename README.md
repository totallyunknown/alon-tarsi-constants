# The Alon-Tarsi constants of orders 11 to 16

This repository accompanies the preprint
[*The Alon-Tarsi constants of orders 11 to 16*](The-Alon-Tarsi-constants-of-orders-11-to-16.pdf) by Nils Juenemann.
It contains the paper, the program that computed the values, the residues of that computation, and a Lean
formalisation of the parts of the paper that do not depend on the block trace formula.

The Alon-Tarsi constant AT(n) is the difference between the numbers of even and odd Latin squares of order n whose
diagonal entries all equal one fixed symbol, divided by (n-1)!. For even n, L^e_n - L^o_n = n! (n-1)! AT(n). The
values for n <= 10 are in the OEIS, sequence [A065711](https://oeis.org/A065711). The paper computes:

| n | AT(n) |
|---:|---:|
| 11 | 9904985329671708711321600 |
| 12 | 10643344143791234193695528976384000 |
| 13 | -73133376277649894424387922335746752512000 |
| 14 | 24040533935192477180932610082418587721375363891200000 |
| 15 | -3995849544144290115745505286477796810240248915853049856000000 |
| 16 | 10226392768122068896613190789663904510054769039698648521737239787470848000000 |

## Contents

| Path | Content |
|---|---|
| `The-Alon-Tarsi-constants-of-orders-11-to-16.pdf` | the preprint |
| `paper/` | its LaTeX source; `make` in this directory builds the PDF with [Tectonic](https://tectonic-typesetting.github.io) |
| `code/` | `atblocks`, the C++ program of Section 4 and Appendix A: planner, kernels, reconstruction and verifier ([code/README.md](code/README.md)) |
| `residues/` | the residues of AT(n) and of every block trace modulo every prime of Table 2 of the paper, about 1 MB |
| `lean/` | the Lean 4 formalisation with Mathlib ([lean/README.md](lean/README.md)) |

## Checking the results

The program needs a C++17 compiler, CMake, GMP, zlib and a BLAS (see `code/README.md`).

    cd code
    cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
    cmake --build build -j 4
    build/atblocks verify          # all six values from residues/, without the kernels, about 10 s
    build/atblocks run 11          # AT(11) from scratch, about 2 s
    build/atblocks traces 14 --data ../residues   # every block trace of order 14 as an integer

`verify` recomputes the plans and weights, checks that the stored block traces of every prime field give the stored
residue of AT(n), and repeats the reconstruction of the paper by the Chinese remainder theorem. `run N` computes
AT(N) for N <= 14 from scratch; single fields of n = 15 and 16 can be recomputed with the optimized kernels and
compared with the stored residues (`code/README.md`).

## Use of AI

AI tools (Claude by Anthropic and Codex by OpenAI) were used in the course of this research, as described at the end
of the paper.

## License

CC BY 4.0 ([LICENSE](LICENSE)) for the paper, the program and the data; the Lean files in `lean/` are under
Apache 2.0 ([lean/LICENSE](lean/LICENSE)).
