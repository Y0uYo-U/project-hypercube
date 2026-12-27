# Formal statements and their limits

Use the [Lean diagnostics](../evidence/axioms.txt) and [audit list](../Audit.lean) together. Names below are relative to `Hypercube`. A theorem name is a starting point for reading its assumptions. It is not a certificate for every prose sentence alongside it.

The manuscripts have separate pagination. **U** is *Query cost and subcube partitions under the uniform distribution*, **L** is *Subcube partitions and local witnesses on the uniform cube* and **C** is *Exact composition and the price of partial information on the uniform cube*. These three drafts are not included.

## Models

* [Basic.lean](../Hypercube/Basic.lean) defines finite binary trees, evaluation, cost and error. A repeated query still costs a probe. The uniform measure includes every input. A fixed error bound applies to the average over inputs and coins.
* [Measures.lean](../Hypercube/Measures.lean) gives `IsA` and `IsSC` as attainment plus lower bound against every admissible tree or cover. Containment and constancy on the whole selected face imply that faces form a partition. A partition of width exactly $d$ alone would give only an upper bound.
* [Seeds.lean](../Hypercube/Seeds.lean) integrates a pointwise tree inequality given the required integrability hypotheses. The construction of a measurable family of finite trees from a general measurable algorithm stopping almost surely is a paper step. For finite input sets take a common full-measure set of seeds, remove repeated probes, and use the countable finite stopping histories. The cleaned family has bounded cost. The unlimited expected cost case is immediate for lower bounds.
* [Local.lean](../Hypercube/Local.lean) represents local witnesses by a rational conditional law on coordinate sets at each input. The probability of each set depends only on the revealed values. [LocalSet.lean](../Hypercube/LocalSet.lean) treats real objectives and infima. The paper identifies the pointwise formulation with locality on a product space. Check the direction of each transfer before interpreting the infimum. In particular a constructed rational witness gives an upper bound even among real weights.

## Uniform costs

| R1 item | Lean entry and scope | Additional argument |
|---|---|---|
| U1 | [Six.exact_powers](../Hypercube/Powers.lean#L128) and `Six.ratio`. Every height, balance, sharp query cost, all variable-width covers, minimum certificate width and the affine bound. [Six.random_curve](../Hypercube/Seeds.lean#L77) adds the optimal seeded error curve. | General stopping reduction as above. The separate single-file extract ends with deterministic statements. |
| U2, rows 1–2 | [Word.explicit_114](../Hypercube/Words.lean#L132), [M.uniform_hard](../Hypercube/Construction.lean#L45) and `M.exponent_114`. The address construction uses finite existence. | From the quantitative bounds to asymptotic notation. Row 3, the general random coloring argument, is on paper. |
| U11 | [Seven.explicit_1155](../Hypercube/SevenExponent.lean#L36) uses a mean-width comparison. [Seven.equal_1155](../Hypercube/SevenPower.lean#L32) and `Seven.all_errors` supply equal-width bounds, with error fixed before selecting parameters. | Row 2, the coloring argument, is on paper. A one-level calculation is insufficient. |
| U13 | [Renew.limiting](../Hypercube/RenewEnd.lean#L63) has quantifiers “for every height and offset, there exist …”. The model uses abstract bijections between equal-size alphabets and choices of injections. The bound has a tax depending on that offset. | Concrete binary indexing, XOR across offsets to obtain one sequence, and the four-input version are paper steps. |
| U16 | No claim of Lean coverage for the proposition with arbitrary input distribution. | Greedy truncation on paper. |
| U17 | [Spread.quadratic_sharp](../Hypercube/Greedy.lean#L143) retains the correction $-(W+2)2^{-W}$ in the exact bound. The older `Spread.quadratic` drops it. [Spread.noisy](../Hypercube/MixBound.lean#L111) constructs a mixture of at most two trees. | The related ordinary-certificate argument is on paper. |
| U18 | [Dilute.no_query_bound](../Hypercube/DiluteGap.lean#L93) gives balanced functions with bounded mean partition width and unbounded exact expected query cost. | The formal construction iterates a fresh switch between $H$ and a fresh bit. The paper also uses a single XOR with a conjunction, which can give a different function. |

## Local witnesses

| R1 item | Lean entry and scope | Additional argument |
|---|---|---|
| L1 row 1 | [LocalGap.powered](../Hypercube/LocalPowers.lean#L21) iterates a fixed gate under its hypotheses. The constructed gate has arity 765952. `LocalGap.family` and [LocalGap.ratio_at](../Hypercube/LocalSet.lean#L161) give existence after renaming at each height. The factor is $196/195$ per level. | Check the correspondence to the random-witness definition and how the fixed gate is instantiated. |
| L1 row 2 and L5 | No Lean declaration for the factor $88064/86017$, the range $1<r<22/21$, or the general limiting calculation. | Paper estimates and selected finite checks. |
| L2 and L6 | [Dilute.no_partition_bound](../Hypercube/DiluteGap.lean#L106) separates mean width from local cost with the smaller at most four. Along with U18 this covers the two highest adjacent pairs. | The other three pairs use earlier examples, the denominator checks and the paper switch argument. The result is for unrestricted functions at $p=1/2$ and exact costs. |

## Composition and previews

| R1 item | Lean entry and scope | Additional argument |
|---|---|---|
| C1 | [Switch.counterexample](../Hypercube/Counter.lean#L61) and `Switch.no_threshold`, a four-bit core and a fixed two-bit OR for all positive mask lengths. | Refutes Conjecture 8.1. It does not refute Question 8.1 about iterates of a fixed masked function. |
| C2–C3 | [Prediction.criterion](../Hypercube/Universal.lean#L100), [Prediction.curve](../Hypercube/UniversalCoins.lean#L15), `Prediction.sharp_iff` and [Sharp.any_outer](../Hypercube/AllOuter.lean#L83). Nonconstant inner function for the full error-curve equivalence. | The online simulation precedent and fixed-law specialization deserve credit. General stopping reduction as above. |
| C4 | [Abstain.criterion](../Hypercube/Criterion.lean#L121) and `Abstain.obstruction` for multiplying by every outer function at large parity lengths. | The outer-function condition differs from testing only self-composition. |
| C5 | [Equal.threshold](../Hypercube/SmallMasks.lean#L149), [Equal.any_outer](../Hypercube/AllOuter.lean#L97) and [Equal.random_curve](../Hypercube/Seeds.lean#L82). For the three-bit all-equal core, $k\ge3$ is necessary and sufficient among positive mask lengths for all depths. | No general structural classification for all arities is claimed. |
| C6 | [Preview.maxima](../Hypercube/Extremum.lean#L40) gives actual greatest values $2p-1$ among symmetric functions and among all functions. [Preview.multi](../Hypercube/SharpFee.lean#L105) handles finite two-point update trees and a fee $C(u)$ with endpoints 0 and 1. | Equivalence of direct reads with two stages, identification with stopped Brownian observations, unbounded stopping, and the fixed-function finite test in §7 are paper arguments. The universal condition does not classify prices for each fixed function. |
| C7 and C8 | No full Lean statements. | Structural attainment and the intermediate family use paper proofs. Small test cases are reproduced by scripts. |
| C supplement S1–S8 | No classification theorem in Lean. | The four-price comparison, the limiting tie, and the finite enumeration need separate review. See [COMPUTATIONS.md](COMPUTATIONS.md). The main parts do not depend on the supplement. |

