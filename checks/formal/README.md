# Finite jet certificate (Lean 4.33.1)

This directory certifies the two jet multiplicity bounds from `../finite.py`:

- For each of the 54 integers `x` with `0 ≤ x < 729`, `9 ∣ x`, and `27 ∤ x+9`, the 512 masks have classes of size at most 3 for the pair `(S mod 81, (S' − e*(S // 81)) mod 81)`, where `e = D'*(D/81)⁻¹ mod 81`.
- At `x = -9`, the 512 masks have classes of size at most 2 for `(S mod 729, S' mod 9)`.

`JetDefs.lean` computes the values and derivatives of the rising factorials by recurrence. It packs each pair of residues into a single natural number, sorts the 512 keys with an explicit insertion sort, and checks that no four (respectively three) adjacent keys are equal. `ordinaryValid` also checks divisibility of `D` by 81, invertibility of `D/81` modulo 81, and the defining congruence for `e`. `JetCover.lean` proves that the generated witnesses cover exactly the 54 cases.

`JetCount.lean` proves that insertion sort preserves the list as a permutation and produces a sorted list. It then proves that the adjacent-key check bounds `List.count` in the original list. `JetMultiplicity.lean` states this count bound for every ordinary case and the exceptional case. Its `ordinaryMultiplicityAll` theorem quantifies over every `x` in the stated range that satisfies the two divisibility conditions.

To rebuild with a Lean 4.33.1 binary directory:

```text
python -B verify.py --bin <lean-bin-directory>
```

The script reruns `finite.py`, compares its output with `finite.json`, regenerates the Lean certificates, compiles in a temporary directory with `--trust=0`, audits theorem axioms, and replays the root module with `leanchecker --fresh`. The fresh replay includes all imported constants. Compilation is sequential with two Lean threads.

The Lean theorems bound the multiplicities of packed keys. The identification with polynomial jets and the injectivity of the elementary packing are read from the formulas. The exact histograms, the separate prime subset-sum bound and the analytic argument are outside this certificate.
