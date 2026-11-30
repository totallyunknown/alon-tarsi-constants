# atblocks: exact Alon-Tarsi constants

This program computes the Alon-Tarsi constant

    AT(n) = (fdels(n) - fdols(n)) / (n-1)!,     3 <= n <= 16,

where fdels(n) and fdols(n) count the even and odd unipotent Latin squares of order n with one fixed diagonal
symbol. For even n, L^e_n - L^o_n = n! (n-1)! AT(n). The method is the block trace formula of the paper
"The Alon-Tarsi constants of orders 11 to 16" (Sections 3 and 4): AT(n) is a weighted sum, over partitions nu,
of traces of products of four maps between small subspaces of Schur modules. The traces are computed modulo
primes and AT(n) is recovered by the Chinese remainder theorem. No Latin square is enumerated.

## Build

Requirements: a C++17 compiler, CMake 3.20 or later, GMP with its C++ interface (gmpxx), zlib, and a BLAS
(Accelerate on macOS; OpenBLAS and libcrypto on Linux).

    cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
    cmake --build build -j 4

This builds the driver `build/atblocks` and six kernel executables: `atblocks-reference`, `atblocks-odd`,
`atblocks-even`, and the same three without BLAS (`*-noblas`), which use scalar modular arithmetic only. Do not
add `-ffast-math` or similar options: the kernels rely on exact binary64 products of bounded integers
(`src/atblocks/exactness.h`). All commands below are run from this directory.

## Checking the results without the kernels

    build/atblocks verify [--data DIR] [--orders 11,12,13,14,15,16]

checks the residue data of the repository (`../residues`, see below) in exact integer arithmetic, without running
a kernel: for every order it recomputes the plan with the planner and the weights by the hook-content formula,
checks that every field has a residue for exactly the partitions of the plan, that complementary partitions have
equal traces (even n), and that the normalised weighted sum of the traces of every field is the residue of AT(n)
in `at-residues.json`; then it repeats the reconstruction of the paper (below) and compares the result with
Table 1. It takes about 10 s for all six orders.

    build/atblocks traces N (--data DIR | --dir RUNDIR) [--out FILE]

reconstructs, for even N <= 14, every single block trace T_nu as an exact integer from the residues of all fields
(Lemmas 3.10 and 3.11 of the paper: the product of the primes exceeds twice H_nu H_nu^c), checks that complementary
partitions have equal traces and that both formulas of Theorem 3.8 give AT(N), and prints the numbers of negative and
vanishing traces, the share of the negative terms and the greatest common divisor (Section 6 of the paper). The
fields come from the residue data (`--data ../residues`, N = 12, 14) or from a run directory of
`run N --work DIR --keep` (N <= 12, seconds); `--out` writes all traces with their weights as CSV.

## Running the kernels

    build/atblocks run N [--threads T] [--ram-gb G] [--seconds S] [--no-blas] [--work DIR] [--keep]

For N <= 14 this runs the reference kernel over all prime fields of the schedule (primes below 2^31, as many as
the bound of Lemma 2.6 needs, plus one control prime) and prints AT(N) and its comparison with the known value.
AT(11) takes about 2 s and AT(12) about 10 s on a laptop with 4 threads; AT(13) and AT(14) need several
minutes and up to 14 GB per kernel process. `--no-blas` uses the kernels without floating point.

    build/atblocks run N --kernel odd|even --prime P

computes one field of the optimized kernels (58957 < P < 65536), for odd and even N respectively. This is a
control, not an integer result.

    build/atblocks run 15|16 [--prime P] [--batch-size B] [--max-new-jobs K] [--work DIR [--resume]]
                             [--target NU[/NU...]] [--cache-gb G]

runs the optimized kernels in packets: n = 15 with the odd kernel in batches of partitions, n = 16 with the
even kernel (second formula of Theorem 3.8 of the paper) in packets of complementary pairs. Every job is a
separate kernel process with a hash-bound receipt in the run directory; `--max-new-jobs` pauses a run and the
same command with `--resume` continues it. A job stopped for a resource reason is split in halves. `--target`
computes only the jobs of the given partitions (for instance `--target 12,11,11,11,10,9`), which is useful to
recompute single block traces and compare them with `../residues/traces/n16.tsv.gz`. A complete field of AT(16)
took several hours with 12 threads and about 28 GB in the original computation; the resource options are
`--threads`, `--ram-gb` (RSS threshold of a kernel process) and `--seconds` (time limit per kernel process).

    build/atblocks plan N [--kernel reference|odd|even] [--both] [--out FILE]

prints the sizes of a plan (partitions, basis nodes, largest rank) and writes the kernel input.

## Residue data

The directory `../residues` holds the results of the computations of Table 2 of the paper, about 1 MB in all:

- `at-residues.json`: for n = 11, ..., 16 the list `[p, AT(n) mod p]` of every field, in the normalisation of the
  paper; the primary fields of the schedule come first, then the control field (none for n = 14).
- `traces/nN.tsv.gz`: tab-separated, a header line `nu` followed by the primes, then one line per partition nu of
  the plan with the residues T_nu mod p in the same order. For n <= 14 these are the traces of the reference kernel,
  for n = 15 of the odd kernel, for n = 16 of the even kernel (the 11056 partitions with at most 15 columns and the
  3388 complements with 16 columns that their traces need).

The values for n = 13 to 16 come from the original computation, those for n = 11 and 12 from runs of this
program. `build/atblocks export N (--archive DIR | --dir RUNDIR)` writes `traces/nN.tsv.gz` from the full archive
of the original computation or from a kept run directory, in the field order of `at-residues.json`, and checks it
like `verify`.

## Reconstruction

The reconstruction is the one of Section 4.2 of the paper (`src/atblocks/crt.h`), and it uses only the facts
proved or cited there (`src/atblocks/paper_inputs.h`). For N <= 14 the primary fields are as many primes below
2^31 as the bound of Lemma 2.6 (Bregman) needs. For N = 15 and 16 the program reconstructs AT(N)/d, with the
divisor d of Corollary 2.5 (computed from Lemma 2.3 and, for 16, the theorem of Stones and Wanless) and the bound
of Lemma 2.7: for 15 from 14 primes below 2^16 and AT(15) modulo 13^2 from Berndsen's congruence, for 16 from 17
primes below 2^16. In each case the next prime is the control field. The original computation of AT(14) consists
of its nine primary fields, so the data have no control field for 14; a fresh run computes one.

## Names in the code and in the paper

The code keeps the names of the original computation. They correspond to the paper as follows.

| In the code | In the paper |
|---|---|
| end type | a partition nu of the summation range whose fixed subspaces are both nonzero (Section 4) |
| Hodge partner, Hodge pair, Hodge orbit | the complement nu^c in the d x n rectangle, the complementary pair {nu, nu^c} (Lemma 3.9) |
| Hodge pairing | the pairing (3.2) between S_nu and S_kappa (Lemma 3.1) |
| zero-weight helper | a complement with n columns: weight 0 in the second formula of Theorem 3.8, but needed for the trace (Section 4.3, A.5) |
| Jackson kernel, Jackson plan, Jackson restriction | the even kernel with the second formula of Theorem 3.8 (from Lemma 3.7), restricted to the partitions with at most n - 1 columns |
| J kernel, J trace | the block trace T_nu of Theorem 3.8 |
| Zappa normalisation, signed normalisation | AT(n) as defined in Section 1 |
| field | the computation modulo one prime |
| catalogue | the list of partitions of a plan with their weights s_nu'(1^m) |
| colour, content | as in Appendix A.1 |
| basis node, rank q | a fixed subspace W_(nu,c) with its basis, and its dimension (Appendix A.2) |
| local row, Pieri row | the local row L of Appendix A.3 |
| gate | the transposition of two colours (Lemma A.1) |
| Gram form, end Gram form | the diagonal contravariant form, the matrix F of the pairing (Appendix A.4) |
| tower, folded tower | the plan of the faster kernels (Appendix A.5) |
| receipt | the record of one kernel process (Appendix A.5) |
| Winograd products, spool, window, receiver | implementation of the dense products and of the memory management of the even kernel |

## Layout

| Path | Contents |
|---|---|
| `src/main.cpp` | command line |
| `src/atblocks/` | planner (end types, bases, rows, towers, packets), kernel processes, receipts, field normalisation, CRT with the divisor, congruence and bounds of the paper (`crt.*`, `paper_inputs.*`), residue data (`residue_data.*`), archive verification |
| `src/atblocks/kernels/reference/` | reference kernel: 31-bit primes, n <= 14 |
| `src/atblocks/kernels/tower/` | folded tower shared by the optimized kernels |
| `src/atblocks/kernels/odd/`, `even/` | optimized kernels: primes between 58957 and 65536 |
| `src/atblocks/kernels/compat/` | Linux replacements for CommonCrypto and malloc/malloc.h |
| `src/core/`, `src/laws/plethysm.*` | exact integer combinatorics, plethysms, the certified Bregman bound, JSON, SHA-256, child processes |

The kernels are the ones that produced the archived traces, restructured (files merged and renamed,
diagnostic and unused entry points removed) without change to the arithmetic. The block traces of the
restructured kernels agree with the archived ones wherever they were compared: all traces of n <= 12, whole
single fields of n = 12 and 14 of the even kernel, and target runs of single traces of n = 15 and 16.

## Full archive

The full archive of the original computation of AT(13) to AT(16) (about 200 MB: the kernel outputs of every field
with ranks and pivots, the plans and catalogues of the runs) is not part of the repository. When it is available,

    build/atblocks verify --archive DIR [--orders 13,14,15,16] [--no-plans]

checks it like the residue data, and in addition the SHA-256 of every archived file, the archived plans against the
planner, and the ranks and pivots of every complementary pair of n = 16.

## License

CC BY 4.0, see `LICENSE` in the root of the repository.
