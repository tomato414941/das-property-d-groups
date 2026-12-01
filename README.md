# Non-cyclic property-D finite group orders (Das Problem 7.1)

This repository contains a standalone Lean 4.35.0 formalization resolving **Problem 7.1** of Angsuman Das, *Finite groups with no two normal subgroups of the same order* ([arXiv:2611.36043v1](https://arxiv.org/abs/2611.36043v1), November 2026).

## Main statements

A finite group `G` has **property D** (`HasPropertyD G`) if distinct normal subgroups have distinct cardinalities:

```text
∀ N₁ N₂ : Subgroup G, N₁.Normal → N₂.Normal → Nat.card N₁ = Nat.card N₂ → N₁ = N₂
```

In `arXiv:2611.36043v1`, Das noted by Lemma 2.1(4) (every finite nilpotent property-D group is cyclic) that a necessary condition for the existence of a non-cyclic group of order `n` with property D is the existence of a non-nilpotent group of order `n`, and asked in Problem 7.1 whether this condition is sufficient.

The two compared theorems in `comparator.json` are:

1. `PropertyD.das_problem_7_1`: for every positive integer `n`, there exists a finite non-cyclic group of order `n` with property D if and only if there exists a finite non-nilpotent group of order `n`.
2. `PropertyD.hasPropertyD_noncyclic_order_iff`: for every positive integer `n`, there exists a finite non-cyclic group of order `n` with property D if and only if `PazderskiCondition n` holds (there exist distinct primes `p, q ∣ n` and `1 ≤ k ≤ v_p(n)` with `q ∣ p^k - 1`).

## Repository layout

- `Challenge.lean`: minimal Mathlib-only statement module (`HasPropertyD`, `PazderskiCondition`, and the two compared theorems with `sorry`).
- `Solution.lean`: imports `PropertyD` and supplies complete, sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `PropertyD/Defs.lean`: core definitions, isomorphism and quotient inheritance (Das Lemma 2.1(1)), cyclicity of finite nilpotent property-D groups (Das Lemma 2.1(4)), cyclicity of the center (Das Lemma 2.1(3)), normal Hall subgroup extensions (Das Theorem 5.1 / Remark 5.2), and coprime direct products (Das Corollary 5.3).
- `PropertyD/GaloisRing.lean`: standalone finite local chain ring (Galois ring) engine `GR(p^m, k) = (ZMod (p^m))[X] / (f)` constructed by elementary Hensel lifting of an irreducible monic factor of `Φ_q` over `ZMod p`, proving its ideal chain `(p^s)` (`0 ≤ s ≤ m`) and `α`-invariant additive subgroup classification.
- `PropertyD/Construction.lean`: constructive sufficiency proof building `G(n) = ((ZMod (p^r) × GR(p^m, k)) ⋊ C_{q^b}) × C_s` for every positive integer `n` satisfying `PazderskiCondition n`, proving `HasPropertyD G(n)` and `¬ IsCyclic G(n)`.
- `PropertyD/Necessity.lean`: self-contained elementary proof of Pazderski's necessity direction (`¬ PazderskiCondition |G| → Group.IsNilpotent G`) via a fixed-point prime-order automorphism lemma and Schmidt–Iwasawa maximal-subgroup counting, combined with `Defs.lean` and `Construction.lean` to prove `problem7_1_tfae`, `das_problem_7_1`, and `hasPropertyD_noncyclic_order_iff`.
- `comparator.json`: Palomar Comparator configuration.
- `formalization.yaml`: structured provenance, scope, automation, and review metadata (`version: v0.4`).
- `PROOF.md`: self-contained mathematical proof note with Lean declaration cross-references.

## Proof overview

See [PROOF.md](PROOF.md) for a self-contained mathematical exposition of the complete proof.

1. **Necessity (`(1) → (2) → (3)`):** Every finite nilpotent group with property D is cyclic (Das Lemma 2.1(4), proved via uniqueness of maximal subgroups in finite `p`-groups). If `n` fails `PazderskiCondition n`, then every finite group of order `n` is nilpotent (Pazderski 1959; proved here elementarily in `PropertyD/Necessity.lean` without transfer or character theory).
2. **Sufficiency (`(3) → (1)`):** Given distinct primes `p, q ∣ n` with `k = ord_q(p) ≤ a = v_p(n)` and `b = v_q(n) ≥ 1`, write `a = m k + r` (`0 ≤ r < k`, `m ≥ 1`) and `n = p^a q^b s` with `gcd(p^a q^b, s) = 1`. Using the Galois ring `GR(p^m, k)` with primitive `q`-th root of unity `α` (`∑_{t < q} α^t = 0`), form `H = (ZMod (p^r) × GR(p^m, k)) ⋊ C_{q^b}` where the generator acts as `(u, v) ↦ (u, α v)`. Averaging over the order-`q` orbit projects onto `ZMod (p^r) × {0}`, forcing every invariant subgroup to split as `U × (p^s)` of order `p^{(m-s)k + j}` (`0 ≤ j ≤ r < k`). Uniqueness of Euclidean division by `k` forces distinct orders, and Remark 5.2 + Corollary 5.3 yield `HasPropertyD (H × C_s)`.

## Prior art and provenance

This package was extracted from [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines/tree/cc1d78124186a4b8260d370ca6a84df3d106f7bf/TruthMines/PropertyD) (commit `cc1d78124186a4b8260d370ca6a84df3d106f7bf`) and ported to Lean 4.35.0 module syntax for Palomar Registry verification.

- Angsuman Das ([arXiv:2611.36043v1](https://arxiv.org/abs/2611.36043v1), November 2026) defined property D, established Lemma 2.1(4), Remark 5.2, and Corollary 5.3, and posed Problem 7.1 as open.
- Marius Tărnăuceanu, *On finite groups without normal subgroups of the same order*, Memoriile Secțiilor Științifice ale Academiei Române, Tome XXVIII (2005), 17–20 (MR 2360443 / 2008i:20023, Zbl 1469.20021), earlier studied the same class of finite groups. Because the full text of Tărnăuceanu (2005) was not publicly accessible online and was not directly inspected, global novelty relative to uninspected print-only literature is explicitly left open.
- Gerhard Pazderski (1959; also Pakianathan–Shankar, *Nilpotent Numbers*, Amer. Math. Monthly 107 (2000), 631–634) characterized nilpotent numbers (`(2) ↔ (3)`).

## Building and verifying

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
```
