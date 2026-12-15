# Exact peak heights for doubling and decimal reversal

Start at 1. A move doubles the current integer or reverses its ordinary decimal
digits, so reversing 120 gives 21. For a target n, let H(n) be the smallest
possible maximum integer visited on a finite path from 1 to n, counting both
endpoints. Set H(n) to infinity when n is unreachable.

## Result

For every even integer k ≥ 6,

$$H(10^k+1)=(12\cdot 10^k+410)(10^k+1).$$

The three smaller even exponents give H(2) = 2, H(101) = 126250 and
H(10001) = 1203220310. Odd exponents give unreachable targets.

For example, every path to 1000001 must visit an integer at least
**12000422000410**. A path exists with precisely that peak. Even for a
target with only seven digits, a search capped at thirteen digits must fail.

[Peak.minimum_peak](Challenge.lean) quantifies over every natural exponent k
and every cap M. It states that a path whose values are all at most M exists
if and only if k is even and M meets the threshold above. Path lengths are
unrestricted. The [solution](Solution.lean) proves that exact claim.

## Why this family requires large intermediate values

Write B = 10^k and P = B+1. Multiplying a short integer by P repeats a decimal
block. Reversal commutes with this multiplication while the two copies are
disjoint or overlap without carrying. This makes the repeated blocks hard to
enter. The proof exploits the carry that finally permits entry.

* **Necessity.** [Barrier](Peak/Barrier.lean) follows paths backwards. A path
  to P for positive k staying below 20 B² has a doubling x → 2x with x ≥ 6 B²,
  x ending in 5 and P dividing x. For even k ≥ 6, a peak below the claimed
  minimum leaves just 21 possible values of x. [Cuts](Peak/Cuts.lean) rules
  out a prefix reaching x or a suffix from 2x to P for each candidate.
  [Tables](Peak/Tables.lean) provides the checked sets, using one parametric
  table for k ≥ 8, along with separate small cases.
* **Attainment.** [Upper](Peak/Upper.lean) builds paths for all even k ≥ 18.
  A fixed sequence of moves adds two zeroes in each of two gaps in an auxiliary
  number, increasing k by two. A second sequence reaches (6B+205)P. Doubling
  attains the claimed peak. Reversing it gives (14·10^(k−1)+21)P. Keeping P
  fixed, another sequence reduces the exponent in the multiplier by eight at
  a time. Four endings finish the path. Explicit paths cover the smaller
  positive even cases.
* **Unbounded parameters.** [Decimal](Peak/Decimal.lean) proves identities for
  blocks separated by arbitrary runs of zeroes or nines via polynomials in
  10^t−1. [Routes](Peak/Routes.lean) proves that checked move sequences give
  bounded paths. [Paths](Peak/Paths.lean) contains the witnesses. The Lean
  kernel checks these data for the whole family.
* **Classification.** [Exact](Peak/Exact.lean) combines the bounds and handles
  odd k by divisibility by 11, which both operations preserve in both directions.

## How to verify

Use the Lean version in [lean-toolchain](lean-toolchain). The project uses the
standard library and has no external package dependencies.

```sh
lake build
lake comparator --config comparator.json
```

The standard Comparator command requires Linux with working Bubblewrap.
The single deliberate `sorry` in the standalone Challenge is the statement
placeholder expected by Comparator. Solution imports only the proof development.
It has no proof gaps and uses only the three standard axioms. The generated
certificates are included as Lean source. Verification requires no external
data, search programs or Python.

## Scope, earlier work and attribution

[OEIS A385194](https://oeis.org/A385194) studies the least number of moves.
The [2015 Math Stack Exchange discussion](https://math.stackexchange.com/questions/1586134/generating-numbers-by-repeated-doubling-and-digit-reversal)
describes the difficulty of finding paths to 10001 and 1000001.
This project determines the minimax cost for one family. The general
reachability conjecture remains outside the result.

The [Left to Solve working notes](https://lefttosolve.com/p/oeis-a385194/agent.txt)
credit @ilpoli with a sharp digit-count obstruction for leaving the multiples
of P backwards, including the carry test (11 December 2026), and @wzwzwz9394
with a reported construction for admissible targets a+b·10^d with nonzero
digits a,b (12 December 2026). The latter includes the even exponents here.
Our claim concerns the exact numerical peak on a complete path starting at 1.
Priority is unconfirmed. No external proof code or unproved result from those
notes is used.

The human maintainer directed the project. OpenAI GPT-6.3 Astra agents in
Codex developed the argument, searched for witnesses, wrote the formalization
and prepared the text. Three agent runs reviewed earlier stages. The completed
formalization has not been independently reviewed by a human. See
[formalization.yaml](formalization.yaml) for sources, scope and automation.
