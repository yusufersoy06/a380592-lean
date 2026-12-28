# Equal-point seasons in double round-robin football leagues

**Yusuf Ersoy · Lean 4.19.0 · v1.0.0**

[Research note](A380592_Lean4.pdf) · [Turkish guide](OKU.txt) · [Terms 1–12](b380592.txt) · [OEIS A380592](https://oeis.org/A380592)

Each pair of labelled teams plays twice. A win earns 3 points, a draw 1 and a loss 0. How many assignments of outcomes to the fixtures give every team the same total?

| Teams | Matches | Equal-point seasons |
|---:|---:|---:|
|9|72|6939097800033895442470737|
|10|90|121040215950296718995771508111153|
|11|110|16892685077134956432626821285067206614729|
|12|132|22118931088839191026886066750466929317175259380715|

## Reproduce

Use Linux x86-64 with Bash and the Lean toolchain specified in lean-toolchain. Both lean and leanc must be on PATH. No Mathlib or external data tables are required. Run from a fresh checkout.

    bash verify.sh smoke
    bash verify.sh

The first command checks the general arguments and the n=8,9 test. The second adds the n=9,10 sums and the full n=11,12 proof. The main computation took about 21 minutes in one eight-thread run. Allow memory headroom, preferably 16 GB. To inspect the statements afterwards run:

    LEAN_PATH=. lean audit.lean

## What the statements mean

[Final.lean](Final.lean) proves A380592_11 and A380592_12. [Result.lean](Result.lean) defines Exactly as the existence of a duplicate-free list containing precisely all length n(n−1) result strings with equal final standings. [Standings.lean](Standings.lean) computes scores directly from match outcomes. [Bridge.lean](Bridge.lean) checks the sums over the feasible score range for n=9,10. The text table and logs are outputs, never inputs.

The proof uses native_decide. Its trust boundary includes the Lean compiler and runtime via Lean.ofReduceBool. See [final.log](final.log) and [audit.log](audit.log). Review and independent replication are welcome.

## Context and attribution

R. Jehn, K. Habermann and M. Lavrov, [Number of ways that a football league can complete with all teams having the same number of points](https://arxiv.org/abs/2503.14509) (2025), give results through n=8. A post by Mete reporting n=9,10 inspired this investigation. No priority claim is made. OpenAI ChatGPT assisted with the algorithm, programming, formal proof, computation and writing.
