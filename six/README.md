# Six bits and two exact optima

[Project home](../README.md) · [Proof guide](../docs/SIX.md) · [AI disclosure](../docs/AI.md)

[SixGate.lean](SixGate.lean) is the complete Lean input for this result. It imports 20 Mathlib modules and no project library. It has no dependency on the seven-bit construction, the classification computations or the separate working note on cuts. The other files support reproducibility and attribution.

Write $G^0$ for one input bit. Replace the six inputs of $G$ by disjoint copies of $G^{h-1}$ to obtain $G^h$. On independent fair bits, for every natural number $h$,

$$
\operatorname{sc}(G^h)=3^h,\qquad a(G^h)=(13/4)^h.
$$

Here $\operatorname{sc}$ minimizes **mean** codimension among all monochromatic subcube partitions. The exact decision tree cost $a$ minimizes the mean number of bit queries. Both minima are attained. The ratio is $(13/12)^h$. The same Lean theorem gives, for every finite deterministic Boolean tree on these inputs,

$$
\mathbb E T\ \ge\ (13/4)^h(1-2\Pr[\text{error}]).
$$

Each iterate is balanced. All costs here are averages over the uniform distribution on the entire cube. This is the separation problem identified in the discussion after Theorem 5.3 of [Köhler-Schindler and Steif, arXiv v1, pp. 28–29](https://arxiv.org/pdf/2408.12995v1#page=28). Their parity-masked all-equal example in Question 8.1 is a different function. The extract makes no claim to solve the general classification in that question.

## Reproduce

Use a short local path. Inspect the source, compare the ZIP digest with a separately supplied copy, and extract into a fresh directory. The verifier rejects additional files, including build artifacts and Git metadata. Run the verifier on an unbuilt archive or a clean extracted copy. All checks in the next command use Python 3.10+ standard library. The Lean run also needs Git, Lake, Lean 4.24.0 and network access for public dependencies unless the local mode below is selected.

```sh
python -IBS -X utf8 VERIFY.py
python -IBS -X utf8 REVIEW.py --work ../six-review-1
```

For an additional comparison to a ZIP held separately, run `python -IBS -X utf8 VERIFY.py --archive /path/to/release.zip` from an already trusted copy. Use `python3` in place of `python` on systems where that is the interpreter name.

The second command above stages three inputs in a new sibling directory, resolves the pinned dependencies, requests the relevant Mathlib cache and runs `lake env lean SixGate.lean`. It checks the four declaration and axiom reports against [lean.txt](lean.txt) and replays [six.py](six.py) against [six.txt](six.txt). It leaves logs under `../six-review-1/evidence/`. Use a new work name for each attempt. It never creates an upstream repository. A cold Lake update can download a large history. [FETCH.py](FETCH.py) checks the nine recorded Git revisions and retries failed or damaged cache downloads up to twice. Keep the logs if the build fails. The cache and Git logs can include local paths. Remove private information before sharing any log.

With an existing compiled Mathlib for this exact version use the following command and replace the paths. Supply `--packages` only if transitive dependencies are outside the Mathlib directory's `.lake/packages`. You are responsible for the provenance of supplied libraries and compiled objects. This mode compares transitive revision pins and constructs the search path from the named directories.

```sh
python -IBS -X utf8 REVIEW.py --work ../six-local-1 --lean-bin /path/to/lean/bin --local-mathlib /path/to/mathlib
```

### Lean alone

Inside a configured Mathlib project at the pinned revision, copy only `SixGate.lean` to the project root and run `lake env lean SixGate.lean`. Alternatively use a disposable copy of this directory and run the commands below. This manual path can fetch a full Mathlib cache. The verifier must run before Lake generates files.

```sh
lake update
lake exe cache get
lake env lean SixGate.lean
```

Expected output contains four types and four axiom reports, with no diagnostics. See the [Mathlib source pin](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and [dependency manifest](DEPENDENCIES.json). The local review used the pinned Lean distribution on Windows. Other machines and operating systems await testing. The axiom union is `propext`, `Classical.choice` and `Quot.sound`. The finite checks of the progress table use `decide +kernel`. The trusted base includes the Lean kernel and the imported library. An axiom listing cannot decide whether a definition captures the intended mathematical object.

## A short reading path

| Lines of SixGate.lean | Check |
|---|---|
| [31–75](SixGate.lean#L31-L75) | A tree may repeat queries. Cost and error average over all assignments, including those on which the algorithm is wrong. |
| [977–996](SixGate.lean#L977-L996) | `Cover.constant` forces the same face and label on every completion. Together with containment this is exactly a partition, allowing variable widths. `MinWidth` ranges even over faces outside any proposed partition. |
| [324–334](SixGate.lean#L324-L334) | If three heads agree, output their common value. Otherwise the unique cyclic 10 at positions $i,i+1$ selects payload $y_i$. The six coordinates are the three heads followed by three payloads. |
| [348–402](SixGate.lean#L348-L402) | `pos` is eight times the conditional probability of true. The signed mean is $m=\mathrm{pos}/4-1$. The table checks all 729 restrictions and 1458 legal next probes. |
| [252–266](SixGate.lean#L252-L266), [671–718](SixGate.lean#L671-L718) | A harmonic mean and a dominating progress function compose on restrictions, so the lower bound admits arbitrary interleaving. |
| [1323–1376](SixGate.lean#L1323-L1376), [1408–1420](SixGate.lean#L1408-L1420) | A once-per-path hypothesis belongs to the exhibited upper tree. The competing trees in the lower bound have no such restriction. |
| [1472–1524](SixGate.lean#L1472-L1524) | `power` renames disjoint blocks by a bijection. `Six.exact_powers` gives both optima, a constant-width witness, a pointwise certificate lower bound and the error inequality. `Six.ratio` allows any rational target ratio. |

The table below compares the paper residual with the complementary integer credit in Lean, for at least two fixed bits.

| $4\lvert m\rvert$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| residual $V$ | 16 | 28 | 24 | 13 | 0 |
| credit $52-V$ | 36 | 24 | 28 | 39 | 52 |

With no fixed bit the credit is zero. With one fixed bit it is 16. A next probe increases mean credit by at most 16, and credit dominates $52|m|$. Thus the one-step rate is $16/52=4/13$. The upper tree reads the first head, then one other head chosen to find a descent. It needs a third head half the time and a payload three quarters of the time. Its mean is $2+1/2+3/4=13/4$.

## Scope and provenance

* The optional command `python -IBS -X utf8 six.py` checks the one-gate calculation by dynamic programming with fractions. The all-height proof is in Lean.
* The randomized optimum and the integral bound are in the full project's `Six.random_curve` and `integrate_bound`. The reduction from almost-sure termination of a general algorithm to finite trees indexed by its random seed remains a paper argument.
* [SOURCES.tsv](SOURCES.tsv) records 18 literal source ranges drawn from 15 Phase I modules. Line numbers start at one. Each digest uses UTF-8, LF and a final newline. The extraction adds imports, module separators, namespace closures and the four final inspection pairs. [SOURCES.sha256](SOURCES.sha256) covers the proof, toolchain and Lake configuration. [PACKAGE.sha256](PACKAGE.sha256) binds every delivered file except itself.
* The descent partition is from [Example 2.4, p. 9 of the same preprint](https://arxiv.org/pdf/2408.12995v1#page=9). The composition argument is closely related to [Ben-David, Blais, Göös and Maystre, Algorithm 1 and Theorem 11](https://arxiv.org/pdf/2208.12896#page=12). No priority claim is made.
* Harry coordinates the project. AI systems contributed to discovery, implementation and review. See [status and attribution](STATUS.md).
