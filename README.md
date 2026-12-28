# Equal-point seasons in double round-robin football leagues

**Yusuf Ersoy · Lean 4.19.0 · v2.0.0**

[Research note](A380592_Lean4.pdf) · [Turkish guide](OKU.txt) · [Terms 1–12](b380592.txt) · [OEIS A380592](https://oeis.org/A380592)

Each pair of labelled teams plays twice. A win earns 3 points, a draw 1 and a loss 0. How many assignments of outcomes to the fixtures give every team the same total?

| Teams | Matches | Equal-point seasons |
|---:|---:|---:|
|9|72|6939097800033895442470737|
|10|90|121040215950296718995771508111153|
|11|110|16892685077134956432626821285067206614729|
|12|132|22118931088839191026886066750466929317175259380715|

## General results

[Proofs in English](Proofs_EN.txt) · [Genel sayım (PDF)](A380592_Tum_n_Ispat.pdf) · [Büyüme ve ispatlar (PDF)](A380592_Buyume_ve_Ispatlar.pdf) · [Lean sources and logs](A380592_v2.0.0.zip)

The two proof packages are in the ZIP above. Extract it before running the commands below. Both use Lean 4.19.0.

- **counting** proves the diagonal coefficient formula for every positive n. In the product over i < j of (x_i^3 + x_i x_j + x_j^3)^2, sum the coefficients of (x_1 ... x_n)^s for 2(n-1) <= s <= 3(n-1). Run `bash counting/build.sh` with Lean on PATH.
- **theory** proves log(a(n)) = n² log(3) + O(n log n), rules out fixed-order linear recurrences with polynomial coefficients, and proves prime congruences. With elan installed, run `cd theory`, `lake update`, `lake exe cache get`, then `lake env bash build.sh`. See AllProofs.lean and check.log inside that directory.

The counting proof uses lists of results. The theory proof uses an independent matrix model with a forced draw on the diagonal, adding two dummy points to every team. No formal equivalence between the two implementations is claimed. The general results use neither native_decide nor numerical tables.

## Reproduce the original numerical results

Use Linux x86-64 with Bash and the Lean toolchain specified in lean-toolchain. Both lean and leanc must be on PATH. No Mathlib or external data tables are required. Run from a fresh checkout.

    bash verify.sh smoke
    bash verify.sh

The first command checks the general arguments and the n=8,9 test. The second adds the n=9,10 sums and the full n=11,12 proof. The main computation took about 21 minutes in one eight-thread run. Allow memory headroom, preferably 16 GB. To inspect the statements afterwards run:

    LEAN_PATH=. lean audit.lean

## Original numerical statements

[Final.lean](Final.lean) proves A380592_11 and A380592_12. [Result.lean](Result.lean) defines Exactly as the existence of a duplicate-free list containing precisely all length n(n−1) result strings with equal final standings. [Standings.lean](Standings.lean) computes scores directly from match outcomes. [Bridge.lean](Bridge.lean) checks the sums over the feasible score range for n=9,10. The text table and logs are outputs, never inputs.

The original numerical proof uses native_decide. Its trust boundary includes the Lean compiler and runtime via Lean.ofReduceBool. See [final.log](final.log) and [audit.log](audit.log). Review and independent replication are welcome.

## Context and attribution

R. Jehn, K. Habermann and M. Lavrov, [Number of ways that a football league can complete with all teams having the same number of points](https://arxiv.org/abs/2503.14509) (2025), give results through n=8. A post by Mete reporting n=9,10 inspired this investigation. No priority claim is made. OpenAI ChatGPT assisted with the algorithm, programming, formal proof, computation and writing.
