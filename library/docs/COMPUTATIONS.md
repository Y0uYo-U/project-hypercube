# What the finite checks cover

Run from a clean source directory with Python 3.10 or newer. Use an empty destination name outside the tree. The comparison is exact after converting CRLF to LF. A diagnostic or a nonzero exit fails the replay. The script checks its own list of inputs before and after the run. Read the source before running it. A manifest establishes consistency within the bundle, not the identity of the sender.

```sh
python -IBS -X utf8 RUN.py --c --cc cc --evidence ../calculation-1
```

Omit both compiler options to run the 17 Python checks alone. This narrower test reads recorded C results and does not repeat enumeration. To use the headerless Clang in the official Lean 4.24.0 Windows distribution add `--no-headers` and name that compiler after `--cc`. Do not use an optimized Python interpreter that omits assertions. See `CHECKS.sha256` for input hashes. The 19 transcripts in `expected/` are comparison data. New transcripts and the run report go to the chosen output directory.

## Five-bit classification

The little-endian bit at position x of a hexadecimal table is the value on the input encoded by x. The classification treats permutations of input positions, independent input negations, and output negation as symmetries. C uses low bit first. The first Python boundary pass labels positions from the high end. The second uses integer masks of the 32 possible inputs.

1. `self5.c` chooses the smaller four-variable face first, then minimizes the second face using the same change of variables. It checks both orientations of all five splittings. Each accepted pair contributes the group size divided by its stabilizer. It checks the sum over the orbits against 2^32. All operations use unsigned masks, with a 32-bit unsigned int and 16-bit unsigned short required. The orbit total uses at least 64 bits.
2. At a restriction with m free bits an optimal ordinary tree has cost in multiples of 2^(-m). Every strategy that can abandon for the original cost c has cost in multiples of 2^(-5-m). This follows by averaging two child values, adding one or taking a minimum with c, itself in multiples of 2^(-5). Thus a unit of 1024 suffices at every transition. The table 0x97000000 has c = 35/16 and capped value 131/64. Both the C price pass and a separate rational Python pass test it, so a unit of 32 would fail. The R1 code checks divisibility by two at each average, and bounds both arguments by 5 times the unit. Costs are at most five by full revelation. The candidate sum plus a query and the sentinel also fit signed 32-bit int.
3. `boundary.py` reads the 20 unclassified representatives, computes ordinary optima, reachability, use probabilities and marked costs with exact fractions. `tickets.py` checks sufficient parameter choices. These computations depend on the mathematical comparison and limiting-tie arguments, which require human review.
4. `boundary_alt.py` independently counts all symmetry classes using the orbit-counting lemma. Each signed input permutation with t cycles fixes 2^t functions without output reversal. With reversal it fixes the same number if every cycle is even, and zero otherwise. It explicitly reconstructs all 20 exceptional orbits and recomputes their optima and the two tests using totals over sets of inputs. Only the 20 table identities come from the first computation before these tests. The final comparisons read the original recorded results. It does not reclassify the other 616106 orbits.

These are finite computations, outside the Lean kernel. Two implementations within the same project are not an external replication.

## Other transcripts

The companion checks reproduce selected numerical constants, small gates, restrictions, small-arity enumeration, switch examples and interleaving tests. The six-bit Python program is a finite calculation. The arbitrary-height statements use separate proofs. The two rounding and comparison cautions above also apply when evaluating the numerical transcripts in isolation.
