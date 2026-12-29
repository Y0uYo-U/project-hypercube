# Project Hypercube

**Boolean function complexity under the uniform distribution**

[中文](README.zh-CN.md) · [Research story](docs/STORY.md) · [Proof guide](docs/SIX.md) · [Reproduce](docs/REPRODUCE.md) · [Related work](docs/PRIOR_WORK.md) · [AI disclosure](docs/AI.md)

How much harder can it be to find an answer than to verify it? Here every input bit is an independent fair coin. Verification uses a fixed partition, so each input has exactly one designated certificate.

## Six coins

![Three vertices A, B, C in a directed cycle. The edges carry X, Y, Z.](docs/six.svg)

If A, B and C agree, return their common value. Otherwise follow the arrows to the unique transition from 1 to 0 and return the bit on that edge. For example, A = 1 and B = 0 select X regardless of C.

A certificate always fixes three bits. An optimal exact algorithm reads **3.25 bits on average**. Now replace each of the six bits by a separate copy of the game. Starting with one bit at height zero, the exact optima at height $h$ are

$$
\mathrm{sc}(G^h)=3^h, \qquad a(G^h)=(13/4)^h.
$$

Their ratio $(13/12)^h$ grows without bound. The lower bound permits switching between unfinished copies. This addresses the question at the end of §5.2 of [Köhler-Schindler and Steif, v1](https://arxiv.org/abs/2408.12995v1).

[Single Lean file](six/SixGate.lean) · [Four declarations with axiom reports](six/lean.txt) · [Try the finite calculation](six/six.py)

## Further results

Here $D$ is the common width of the exhibited partition. The first two rows concern balanced families with independent fair inputs and average error at most $1/3$, including finite random mixtures of decision trees.

| Result | Lean source |
|---|---|
| Expected query cost $\Omega(D^{1.14})$ by two constructions | [Explicit words](library/Hypercube/Words.lean) · [Shared addresses](library/Hypercube/Exponent.lean) |
| Expected query cost $\Omega(D^{1.155})$ | [Seven-bit construction](library/Hypercube/SevenPower.lean) |
| Partition cost versus local witnesses, $\mathrm{sc}/\ell\ge(196/195)^h$ | [Local sets](library/Hypercube/LocalSet.lean) |
| A separate family with $\ell\le4$ and unbounded $\mathrm{sc}$ | [Dilution](library/Hypercube/DiluteGap.lean) |
| Conjecture 8.1 fails. In Question 8.1 the three-bit all-equal example has exact threshold $k=3$ among positive mask lengths | [Counterexample](library/Hypercube/Counter.lean) · [Threshold](library/Hypercube/SmallMasks.lean) |
| Questions 7.3–7.4 in the two-stage model. Both maxima are $2p-1$ for $1/2<p<1$ | [Preview prices](library/Hypercube/Extremum.lean) |

[Scope of formal proofs](library/docs/CLAIMS.md) · [Finite computations](library/docs/COMPUTATIONS.md) · [Audit declarations](library/Audit.lean)

## Status

Harry initiated and organized this project and maintains the repository. AI systems contributed substantially to discovery, proofs, implementation and review. Independent human mathematical review is pending. No priority claim is made. The manuscripts and the separate unresolved extension are outside this repository.

## License

The code, tests, documentation (including STORY) and illustrations in this repository are available under the [Apache License 2.0](LICENSE) to the extent we have rights to license them. Third-party materials retain their own terms. See [NOTICE](NOTICE) for attribution and scope.

Software version 0.1.0
