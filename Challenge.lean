module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Property D in Finite Groups (Das Problem 7.1)

A finite group `G` has **property `D`** (Angsuman Das, *Finite groups with no two normal subgroups
of the same order*, `arXiv:2611.36043v1`, Definition 1.1; earlier studied by Marius Tărnăuceanu,
2005, MR 2360443 / Zbl 1469.20021) if any two normal subgroups of `G` with the same cardinality are
equal:

  `∀ N₁ N₂ : Subgroup G, N₁.Normal → N₂.Normal → Nat.card N₁ = Nat.card N₂ → N₁ = N₂`.

In `arXiv:2611.36043v1`, Problem 7.1 asks for which positive integers `n` there exists a non-cyclic
group of order `n` with property `D`, noting by Lemma 2.1(4) that the existence of a non-nilpotent
group of order `n` is necessary and asking whether it is sufficient.

This challenge states two theorems:
1. `das_problem_7_1`: For every positive integer `n`, there exists a finite non-cyclic group of
   order `n` with property `D` if and only if there exists a finite non-nilpotent group of order `n`.
2. `hasPropertyD_noncyclic_order_iff`: Explicit arithmetic characterization via Pazderski's
   condition (`∃ distinct primes p, q ∣ n` and `1 ≤ k ≤ v_p(n)` with `q ∣ p^k - 1`).
-/

@[expose] public section

namespace PropertyD

/-- A finite group `G` has property `D` (Das, Definition 1.1) if distinct normal subgroups have
distinct cardinalities. Intended for `[Finite G]`. -/
def HasPropertyD (G : Type*) [Group G] : Prop :=
  ∀ N₁ N₂ : Subgroup G, N₁.Normal → N₂.Normal → Nat.card N₁ = Nat.card N₂ → N₁ = N₂

/-- Pazderski's arithmetic condition for the existence of a non-nilpotent finite group of order `n`:
there exist distinct primes `p, q ∣ n` and `1 ≤ k ≤ v_p(n)` with `q ∣ p^k - 1`. -/
def PazderskiCondition (n : ℕ) : Prop :=
  ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n ∧
    1 ≤ k ∧ k ≤ n.factorization p ∧ q ∣ p ^ k - 1

/-- **Das Problem 7.1 (`arXiv:2611.36043v1`, Section 7):**
For every positive integer `n`, there exists a finite non-cyclic group of order `n` with property
`D` if and only if there exists a finite non-nilpotent group of order `n`. -/
theorem das_problem_7_1 {n : ℕ} (hn : n ≠ 0) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G) ↔
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ ¬ Group.IsNilpotent G) := by
  sorry

/-- **Arithmetic Characterization of Non-Cyclic Property-`D` Orders (`arXiv:2611.36043v1`,
Problem 7.1):**
For every positive integer `n`, there exists a finite non-cyclic group of order `n` with property
`D` if and only if `PazderskiCondition n` holds. -/
theorem hasPropertyD_noncyclic_order_iff {n : ℕ} (hn : n ≠ 0) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G) ↔
    PazderskiCondition n := by
  sorry

end PropertyD
