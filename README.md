# Linear register complexity and fastness of GL(n,q)

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

**Can nonlinear permutation instructions shorten a linear permutation program?** No. Suppose each step sees all the registers, writes only its prescribed register and has no extra storage. For an invertible linear target over a field, the same schedule of permutation steps works with linear permutations, allowing idle writes. Deleting the idle writes gives equality of minimum lengths.

[Paper PDF](paper/paper.pdf) · [Readable source](paper/paper.md) · [Lean verification](VERIFY.md) · [Theorem index](metadata/results.json) · [Citation](CITATION.cff)

**Substantial AI use.** OpenAI Codex contributed to the research, formal arguments, software, writing and checks. See [methodology and review status](AI_USE.md). Independent human verification and peer review are outstanding.

## Which question does this address?

Cameron, Fairbairn and Gadouleau give the prime-field question as [Conjecture 2.4](https://cjtcs.cs.uchicago.edu/articles/2014/7/cj14-07.pdf#page=8) and the finite-field question in [Computing in matrix groups without memory](https://cjtcs.cs.uchicago.edu/articles/2014/8/cj14-08.pdf#page=4). The proof of [equal minima](lean/Fastness.lean) includes existence of a word. [Interleaving](lean/Shuffle.lean) shows that minimum lengths add on products of linear permutations. Conjecture 2.5 also allows arbitrary permutations in the two blocks. That case is outside this result. No priority determination is claimed.

## What happens when a schedule fails?

Let the linear map $T$ initialize the state from a vector of $n$ inputs and let the linear map $A$ specify the required final state. Each instruction can add any vector in its assigned write subspace. At cut $j$ let $X_j,Y_j$ be the spans of the past and future write spaces. Set

$$
 H_j=A(T^{-1}X_j)\cap Y_j,\quad B_j=X_j\cap Y_j,\quad
 k=\max_j(\dim H_j-\dim B_j).
$$

Let $d$ be the rank of $A-T$ after projecting away the total writable span and let $a=\dim H_0$. The smallest error rank over linear programs is $d+k$. Over a finite field of size $q$, the greatest possible number of successes with $N\ge1$ memory symbols is

$$
                 \min(N,q^{k-a})\,q^{n-d-k}.
$$

This counts inputs on which **every** output is correct. A message computed once from the initial state attains the optimum over arbitrary deterministic programs with rewritable memory. $N=1$ means no side information. Partially initialized registers and singular maps are allowed.

| Question | Lean source |
| --- | --- |
| Which subspace schedules work exactly? | [Cut criterion](lean/CutCriterion.lean) and [finite-field comparison](lean/OptimalSuccess.lean) |
| How do we construct a write? | [One form on two flags](lean/Flags.lean) and [rank-one updates](lean/RankOneWrites.lean) |
| How close can a linear program come? | [Best rank](lean/BestRank.lean) |
| Can a nonlinear program do better? | [Counting injection](lean/CutPacking.lean) and [optimal success](lean/OptimalSuccess.lean) |
| How much does each message symbol buy? | [Arbitrary alphabet](lean/AlphabetOptimum.lean), [scratch reset](lean/Reset.lean) and [randomization](lean/Randomized.lean) |
| When does pooling jobs help? | [Signed deficits](lean/Pooling.lean) |
| Which inputs can be confused? | [Common measurements](lean/CommonMeasurements.lean) and [graph counts](lean/GraphCounts.lean) |

## Try the construction

Use Python 3.11 or newer. No third-party packages are required for the examples.

```sh
python3 -B checks/check_messages.py
python3 -B scripts/examples.py
```

The first command builds and replays a program that swaps two three-bit blocks in two writes. Out of 64 inputs, three memory symbols give 24 successes, five give 40 and eight give all 64. The second command includes exhaustive small searches. See the [recorded results](evidence/examples.log).

[The linear solver](checks/linear_instructions.py) exposes `profile`, `synthesize` and `closest` over the rationals or a prime field. [The message solver](checks/messages.py) gives an encoder and a list of affine programs over a prime field. The latter explicitly enumerates the messages it uses. Neither implementation is part of the Lean proof.

## Check the proofs

The [verification guide](VERIFY.md) covers the pinned Lean and Mathlib environment, source checksums, dependency audit and paper build. [The verification log](evidence/lean.log) records a clean run on 27 modules with 54 named dependency reports. A reader checking the scope should begin with [permutation semantics](lean/RegisterFast.lean), [linear and arbitrary program semantics](lean/RegModel.lean) and [the two memory models](lean/Alphabet.lean).

## Version and review

[Version 0.1.0](https://github.com/joshnunley/linear-register-complexity/releases/tag/v0.1.0) includes the [paper](paper/paper.pdf), proofs and reproducibility files. See the [citation metadata](CITATION.cff) and [AI use and review record](AI_USE.md). No priority determination or peer review is claimed.
