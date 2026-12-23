# Sharp Bounds for Majority Obstructions in Prime-Divisor Assignment Fibres

**Checksums and error detection with category equations**

Verification materials for Pauli Rikula's paper. The Lean project and Python
audit run separately. Neither imports the compiler or the manuscript's
experiment driver. Both were prepared with AI assistance. This is independence
of implementation, with no claim of an independent human review.

## Replay

From the repository root, with the toolchain in [lean-toolchain](lean-toolchain)
and Python 3.12, run

```bash
lake build
lake env leanchecker -v Cutoff Checksum Window Alternatives
python3 -I -S -B verify.py
python3 -I -S -B verify_checksum.py
python3 -I -S -B verify_windows.py
python3 -I -S -B verify_alternatives.py
```

All four Lean modules use the standard toolchain and are default Lake targets. The Python checks require no downloads,
arguments or data files. Errors produce a nonzero exit even under Python
optimization. [GitHub Actions](https://github.com/kummahiih/exact-cutoff-classification/actions)
runs the same checks. This repository reports its own results. A journal
replay is separate.

## Checksum theorem and proof scope

A trusted tag is fixed before the possibly damaged word is read. The model
allows one ordinary category equation per tag on the original positions.
Its solutions are closed under coordinatewise majority. For a payload of
`c` bits, every error of weight below `d` and every nonwrapping burst of
span at most `B` can be detected with exactly `max(B, c - floor(c/d))`
trusted bits. This is the minimum under that equation restriction.

[Checksum.lean](Checksum.lean) proves three steps for arbitrary finite words.

| Declaration in namespace `Checksum` | What it establishes |
| --- | --- |
| `relative` | Equality of relative bits within a group means that the entire group changes together or stays fixed. |
| `realized` | In a majority-closed class the columns linked to an active coordinate by fixed XOR are exactly the difference set of a pair of rows. |
| `group_lower_bound` | A lower bound on weighted distance applies to each of those groups. |

The translation of equations to majority closure, packing and counting,
the burst construction, and the formula for weights 4 and 6 remain written
proofs. Kernel replay covers the named Lean results only.

[verify_checksum.py](verify_checksum.py) independently checks the following.

- All 65,812 subsets of binary cubes of dimensions 1 through 4, including
  empty classes. The counts closed under majority are 4, 16, 166 and 4,170.
  The maximum class size is checked for each distance and span in the grid.
- All payloads and protected errors for 240 parameter triples with length
  at most 8, including an independent search over disjoint supports.
- All 28,224 profiles with 0 through 20 items of each weight and target
  distance 1 through 64, by dynamic programming over all first groups.
- The example `A6 3C 91` with tag `9A 37`. All 255 nonzero undetected masks
  have weight at least 3 and span at least 17, and both minima occur.

## Circular windows and simultaneous faults

The companion chapter CCVII studies one event with up to `q` circular
windows of `B` bits and `t` further bit flips. Windows may overlap or
cross the end. Write `M = c - q*B` and `L = t + 1`. When `M >= L`, the
minimum safe group size is `s = L + q*ceil(L*B/M)`. The optimal trusted
length is `c - floor(c/s)`. If `M < L`, every word must have a distinct
tag. For unknown errors and known erasures, double the unknown budgets
and then add the erasure budgets. All windows have the same maximum span.

[Window.lean](Window.lean) checks arithmetic steps for arbitrary natural
numbers under the hypotheses in each declaration.

| Declaration in namespace `Window` | What it establishes |
| --- | --- |
| `dense` | A cumulative count with period increment `m` over `c` positions has a window with at least the ceiling of the average count. |
| `fit`, `peel` | The density inequality and the inductive bound on survivors imply the required lower bound before the deletion. |
| `before`, `period_hits`, `separated` | Prefix counts for the constructed positions, periodicity and disjoint layers. |
| `lower`, `upper`, `construction` | Bounds for window populations, including the upper bound at the proposed size. |

The argument that a cover of the shorter ring lifts after reinserting a
window, the packing-to-tag reduction and the mixed decoding theorem are
written proofs. The Lean results do not certify the Python implementation.

[verify_windows.py](verify_windows.py) builds error sets from actual
windows, forms all pairwise differences and uses a subset recurrence to
maximize the number of disjoint safe groups. It checks detection and
correction for 3,850 profiles each with `1 <= c <= 10`, `0 <= B,t <= c`
and `1 <= q <= c`. It checks mixed errors and known erasures for 432
profiles through six positions, with each of the four budgets zero or one.
These are finite checks of support families and voting. The collection
tests the byte order and actual category equations separately.

## Equality classes and unannounced fault types

[CCVII, Theorem 4](https://github.com/kummahiih/python-lattice-filtration-equations/blob/31ffc095abc3bfe4e4f13d27d2fc99f7a54e24d3/doc/circular-checksums.md#the-circular-classification)
asks when an ordinary equation permits the elementary lower bound from
deleting damaged positions. [CCVIII](https://github.com/kummahiih/python-lattice-filtration-equations/blob/31ffc095abc3bfe4e4f13d27d2fc99f7a54e24d3/doc/alternative-faults.md)
compares two readers when the fault type is unknown. The first uses
the numbers of errors within a group and its core. The second requires
the original word to be strictly closest on the surviving positions.

[Alternatives.lean](Alternatives.lean) isolates steps under explicit
hypotheses. The arguments in the chapter connect them.

| Declaration in namespace `Alternatives` | What it establishes |
| --- | --- |
| `signed_shift` | A Boolean function on a full cube preserving majority and separating one edge copies or complements the corresponding coordinate. |
| `slide` | If every consecutive block of a given length has each color exactly once, the color sequence has that period. |
| `periodic_safe` | For a periodic group at the puncturing bound, the safety inequality is equivalent to the divisibility and scattered-error conditions. |
| `average`, `band`, `top` | The diagonal bounds control the mixed threshold. The ceiling test can use a fixed denominator. Pairs at the largest ceiling require more positions than the cutoff for smaller ceilings. |
| `unique_guess` | Given the survivor counts and the separating inequality, opposite leader guesses cannot both pass the two count tests. |
| `ordered_hits` | Given counts in two lists with the largest counts assigned to errors, a lower bound for combined window hits implies the required lower bound for error hits. |
| `strict_vote`, `interval_iff` | Rewrite the Hamming comparison as a sum of two counts. Given the capacities in a band of sizes, the failing values form one interval, possibly empty. |
| `nearest_gap` | For a group of size 3q+2 with 2q flips, distances tie for q equal to two and favor the other endpoint for q greater than two. |

[verify_alternatives.py](verify_alternatives.py) checks 52,448 cases for
lengths one through eight and all spans. It tries sets of one to three
profiles with zero to two bursts and zero to three scattered flips. The
two shared erasure budgets are each zero or one. Actual XOR difference
sets with erasures and exhaustive packings give an independent comparison
to the pairwise cost. The script also checks the 15-bit ambiguity,
all 65,812 cube subsets through four bits for class shape and periodicity
at equality, and both published short codes from
[García Villalba, Sandoval Orozco and Blaum](https://doi.org/10.1016/j.cam.2014.12.022).

The strict Hamming audit compares **every** group size with the
capacity criterion for 3,564 choices of length, width, error and
erasure budgets, giving 19,440 size checks through eight positions.
Each of the four budgets ranges from zero to two. For every candidate
difference the audit tests surviving distances, allowing the erasures
to remove as many correct positions as possible. It uses no slot
construction, interval search or decoder from the collection.

The proofs translating the error model to pairwise sums, classifying
all optimal partitions and implementing the linear-time design remain
partly on paper. The window capacity and its attainment for all sizes are
assumptions of the strict-nearest arithmetic reduction. The independent
program uses explicit pair enumeration for the unknown-type cost.
Tests of the fast algorithm and byte decoder live in the collection.
Neither implementation is verified by Lean.

## Cutoff proof map

| Declaration in namespace `Cutoff` | What it establishes |
| --- | --- |
| `sharpTable`, `gapTable` | From six or seven binary columns, generate all choices and retain equal named counts. The first minimum is 5. The second is 4, rising to 5 with the specified anchor. |
| `reflects`, `exactMinimum`, `obstructionPad`, `sharpWithFixed`, `gapWithFixed` | Connect the Boolean search to quantified missing votes. Prepending arbitrary common entries preserves existence at each width bound. |
| `shortTables`, `repeatedPair` | Check local obstructions on two and three parents, and all twelve ways to add a repeated pair to an oriented four-cycle with its chords. |
| `switchTable` | Check the four-row closed example on the five variable columns at 169. |
| `necessary`, `finiteCriterion` | Four primes satisfying the arithmetic criterion force a listed cutoff. The converse below 841 uses explicit quartets. |
| `arithmeticCriterion` | For all cutoffs, equivalence between the quartet criterion and the two ranges, conditional on four primes in (x/2, x] for every integer x at least 29. |
| `edgesSuper`, `stoppingRule` | Prove superadditivity of the edge count and propagate strict misses from an entire interval of blocks to the infinite tail. |
| `tiedInverse`, `blockReduction`, `recovery` | At arrival 19 the live reading 1/364 permits exactly 169 and 268. Adding the arithmetic criterion selects 169, without a prime-distribution hypothesis. |

Here `prime` is trial division and `Quartet n` means four increasing primes
a, b, c, d with a at least 5, d squared at most n, and a squared times b
greater than n. The premise in `arithmeticCriterion` is the interval result
for the fourth Ramanujan prime. The paper cites [Sondow](https://arxiv.org/abs/0907.5232).
The premise is a function argument.

In the binary tables each column has two distinct possible parents.
Taking the repeated parent is exactly voting on incidence bits in these
tables. The rows have equal length by construction. The general
graph reduction, the identification of the variable columns with the
sieve fibres, the external prime theorem and the derivation of the
observation from the probability model remain mathematical arguments
in the paper. The complete classification of arbitrary fibres has
**not** been formalized end to end.

## Independent cutoff audit

[verify.py](verify.py) reconstructs the factors of every integer through
1000. It groups assignments by named counts and compares literal votes
with complete row sets. Directed cuts detect strong components in the
reduced examples. In the graph census, exhaustive cycle masks replace
the producer's pivot construction. For the tied reading the script
counts edges by larger endpoint, separately from Lean's floor sums.

- Cutoffs 2 through 30 give 1,125 bases, including 1,014 in nonclosed fibres.
- At 169 the sharp and closed fibres each have four rows. Their difference
  lattices have ranks three and two. The closed example has 219 incidences.
- The six-column construction is tested at 169–174 and 289–1000.
- With priority for 2 then 3, the intervals 175–244, 245–274 and 275–288
  give 10, 14 and 22 strong fibres per cutoff.
- The graph census covers 52,528 strong simple supports on two through five
  labelled vertices and 4,568 single duplications through order four.
- The script checks the finite part of the inverse at arrival 19, the eight
  bases for the tail induction, and witnesses at 169 and 268. At arrival 15
  and reading 1/300, at least 307 and 332 survive the filter.

The finite checks do not prove an unbounded classification.
