module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Finite Local Chain Ring (Galois Ring) Engine

Given distinct primes `p ≠ q` and an exponent `m ≥ 1`, let `k = orderOf (p : ZMod q)`.
This module constructs the Galois ring `R = GR(p^m, k) = (ZMod (p^m))[X] / (f)` by elementary
Hensel lifting of an irreducible monic factor `f̄ ∣ Φ_q` over `ZMod p` to `ℤ[X]` modulo `p^m`,
and proves its complete structural theory:

1. `Nat.card R = p ^ (m * k)`.
2. `R` contains a root `α` of `Φ_q(X) = ∑_{t < q} X^t` with `α ^ q = 1`, `α ≠ 1`, and
   `∑_{t < q} α ^ t = 0`.
3. `R` is a finite local principal ideal chain ring: every element outside `(p)` is a unit, and
   every ideal of `R` equals `Ideal.span {(p : R) ^ s}` for some `0 ≤ s ≤ m`, of cardinality
   `p ^ ((m - s) * k)`.
4. Every additive subgroup of `R` invariant under multiplication by `α` is an ideal of `R`.
-/

set_option autoImplicit false

@[expose] public section

namespace PropertyD

open Polynomial

/-- The `q`-th prime cyclotomic polynomial `1 + X + ... + X^{q-1}` over `ℤ`. -/
noncomputable def cyclotomicPrime (q : ℕ) : ℤ[X] :=
  ∑ t ∈ Finset.range q, X ^ t

theorem cyclotomicPrime_mul_X_sub_one (q : ℕ) :
    cyclotomicPrime q * (X - 1) = X ^ q - 1 := by
  unfold cyclotomicPrime
  exact geom_sum_mul X q

theorem cyclotomicPrime_natDegree {q : ℕ} (hq : 1 ≤ q) :
    (cyclotomicPrime q).natDegree = q - 1 := by
  have hmul := cyclotomicPrime_mul_X_sub_one q
  have hX1 : (X - 1 : ℤ[X]).Monic := monic_X_sub_C 1
  have hq0 : 0 < q := by omega
  have hXq : (X ^ q - 1 : ℤ[X]).natDegree = q := by
    have h1 : (1 : ℤ[X]).natDegree < (X ^ q : ℤ[X]).natDegree := by
      simp [hq0]
    rw [natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hne : cyclotomicPrime q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    have hdeg := congrArg natDegree hmul
    rw [natDegree_zero, hXq] at hdeg
    omega
  have hdeg := congrArg natDegree hmul
  have hX1_deg : (X - 1 : ℤ[X]).natDegree = 1 := by
    rw [← C_1, natDegree_X_sub_C]
  rw [natDegree_mul hne hX1.ne_zero, hX1_deg, hXq] at hdeg
  omega

theorem cyclotomicPrime_monic {q : ℕ} (hq : 1 ≤ q) :
    (cyclotomicPrime q).Monic := by
  have hmul := cyclotomicPrime_mul_X_sub_one q
  have hX1 : (X - 1 : ℤ[X]).Monic := monic_X_sub_C 1
  have hXq : (X ^ q - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by omega)
  have hlead := congrArg leadingCoeff hmul
  rw [leadingCoeff_mul, hX1.leadingCoeff, mul_one, hXq.leadingCoeff] at hlead
  exact hlead

theorem orderOf_prime_zmod_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    0 < orderOf (p : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  have hord : orderOf hu.unit = orderOf (p : ZMod q) :=
    (orderOf_injective (Units.coeHom (ZMod q)) Units.val_injective hu.unit).symm
  rw [← hord]
  exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite hu.unit)

theorem dvd_pow_orderOf_sub_one {p q : ℕ} (hp : p.Prime) :
    q ∣ p ^ orderOf (p : ZMod q) - 1 := by
  have hpow : (p : ZMod q) ^ orderOf (p : ZMod q) = 1 := pow_orderOf_eq_one _
  have h1 : ((p ^ orderOf (p : ZMod q) : ℕ) : ZMod q) = 1 := by
    simp [Nat.cast_pow, hpow]
  have hge : 1 ≤ p ^ orderOf (p : ZMod q) := Nat.one_le_pow _ _ hp.pos
  have h0 : ((p ^ orderOf (p : ZMod q) - 1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub hge, Nat.cast_one, h1, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp h0

/-- Helper: a polynomial sum of terms `C (c i) * X ^ i` for `i < d` has degree `< d`. -/
private theorem degree_sum_range_lt (d : ℕ) (c : ℕ → ℤ) :
    (∑ i ∈ Finset.range d, C (c i) * X ^ i).degree < (X ^ d : ℤ[X]).degree := by
  rw [degree_X_pow]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hle : (∑ i ∈ Finset.range d, C (c i) * X ^ i).degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
      refine (degree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_)
      rw [Finset.mem_range] at hi
      calc
        (C (c i) * X ^ i).degree ≤ (C (c i)).degree + (X ^ i).degree := degree_mul_le _ _
        _ ≤ 0 + (i : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
        _ = (i : WithBot ℕ) := zero_add _
        _ ≤ ((d - 1 : ℕ) : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt hi)
    exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (Nat.sub_lt hd zero_lt_one))

/-- Lift a polynomial over `ZMod p` to `ℤ[X]` via `ZMod.val`. -/
noncomputable def liftPolyZMod {p : ℕ} (g : (ZMod p)[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (g.natDegree + 1), C ((g.coeff i).val : ℤ) * X ^ i

theorem liftPolyZMod_map {p : ℕ} [NeZero p] (g : (ZMod p)[X]) :
    (liftPolyZMod g).map (Int.castRingHom (ZMod p)) = g := by
  ext n
  rw [Polynomial.coeff_map, liftPolyZMod, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (g.natDegree + 1)) n]
  split_ifs with hn
  · simp
  · have hlt : g.natDegree < n := by
      rw [Finset.mem_range] at hn
      omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

/-- Lift a monic polynomial over `ZMod p` to a monic polynomial over `ℤ` of the same degree. -/
noncomputable def liftMonicZMod {p : ℕ} (f : (ZMod p)[X]) : ℤ[X] :=
  (∑ i ∈ Finset.range f.natDegree, C ((f.coeff i).val : ℤ) * X ^ i) + X ^ f.natDegree

theorem liftMonicZMod_monic {p : ℕ} (f : (ZMod p)[X]) : (liftMonicZMod f).Monic := by
  unfold liftMonicZMod
  rw [add_comm]
  exact (monic_X_pow f.natDegree).add_of_left
    (degree_sum_range_lt f.natDegree (fun i => ((f.coeff i).val : ℤ)))

theorem liftMonicZMod_natDegree {p : ℕ} (f : (ZMod p)[X]) :
    (liftMonicZMod f).natDegree = f.natDegree := by
  unfold liftMonicZMod
  rw [add_comm,
    natDegree_add_eq_left_of_degree_lt
      (degree_sum_range_lt f.natDegree (fun i => ((f.coeff i).val : ℤ))),
    natDegree_X_pow]

theorem liftMonicZMod_map {p : ℕ} [NeZero p] {f : (ZMod p)[X]} (hf : f.Monic) :
    (liftMonicZMod f).map (Int.castRingHom (ZMod p)) = f := by
  ext n
  rw [Polynomial.coeff_map, liftMonicZMod, coeff_add, Polynomial.finsetSum_coeff, coeff_X_pow]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range f.natDegree) n]
  by_cases hlt : n < f.natDegree
  · have hne : n ≠ f.natDegree := ne_of_lt hlt
    simp [Finset.mem_range.mpr hlt, hne]
  · by_cases heq : n = f.natDegree
    · subst heq
      simp [hf.coeff_natDegree]
    · have hgt : f.natDegree < n := by omega
      simp [Finset.mem_range, hlt, heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- If `P ∈ ℤ[X]` reduces to `0` modulo `p`, then `P = p * Q` for some `Q ∈ ℤ[X]`. -/
theorem exists_eq_C_mul_of_map_zmod_eq_zero {p : ℕ} {P : ℤ[X]}
    (h : P.map (Int.castRingHom (ZMod p)) = 0) :
    ∃ Q : ℤ[X], P = C (p : ℤ) * Q := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i / (p : ℤ)) * X ^ i, ?_⟩
  ext n
  rw [coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (P.natDegree + 1)) n]
  split_ifs with hn
  · have hcoeff : (P.coeff n : ZMod p) = 0 := by
      have := congrArg (fun Q => Q.coeff n) h
      simpa [Polynomial.coeff_map] using this
    have hdvd : (p : ℤ) ∣ P.coeff n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcoeff
    exact (Int.mul_ediv_cancel' hdvd).symm
  · have hgt : P.natDegree < n := by
      rw [Finset.mem_range] at hn
      omega
    rw [mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Over `ZMod p` (for distinct primes `p ≠ q`), `Φ_q` has an irreducible monic factor `f̄` of exact
degree `k = orderOf (p : ZMod q)`, coprime to its cofactor `ḡ`. -/
theorem exists_irred_factor_cyclotomicPrime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ f_bar g_bar : (ZMod p)[X],
      f_bar.Monic ∧ Irreducible f_bar ∧ f_bar.natDegree = orderOf (p : ZMod q) ∧
      (cyclotomicPrime q).map (Int.castRingHom (ZMod p)) = f_bar * g_bar ∧
      IsCoprime f_bar g_bar := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let Φp : (ZMod p)[X] := (cyclotomicPrime q).map (Int.castRingHom (ZMod p))
  have hΦp_monic : Φp.Monic := (cyclotomicPrime_monic hq.one_lt.le).map _
  have hΦp_deg : Φp.natDegree = q - 1 := by
    rw [(cyclotomicPrime_monic hq.one_lt.le).natDegree_map, cyclotomicPrime_natDegree hq.one_lt.le]
  have hΦp_not_unit : ¬ IsUnit Φp := by
    intro hu
    have hdeg0 : Φp.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have : 2 ≤ q := hq.two_le
    omega
  obtain ⟨f0, hf0_irred, hf0_dvd⟩ :=
    WfDvdMonoid.exists_irreducible_factor hΦp_not_unit hΦp_monic.ne_zero
  let f_bar : (ZMod p)[X] := C (f0.leadingCoeff⁻¹) * f0
  have hf0_ne : f0 ≠ 0 := hf0_irred.ne_zero
  have hlc_ne : f0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0_ne
  have hcu : IsUnit (C (f0.leadingCoeff⁻¹) : (ZMod p)[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
  have hassoc_f0 : Associated f0 f_bar := associated_unit_mul_left f0 _ hcu |>.symm
  have hf_irred : Irreducible f_bar := hassoc_f0.irreducible hf0_irred
  have hf_monic : f_bar.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  have hf_dvd : f_bar ∣ Φp := hassoc_f0.dvd_iff_dvd_left.mp hf0_dvd
  obtain ⟨g_bar, hfg⟩ := hf_dvd
  -- First prove `IsCoprime f_bar g_bar` via the derivative of `X^q - 1`.
  have hcop : IsCoprime f_bar g_bar := by
    rw [hf_irred.coprime_iff_not_dvd]
    intro hfg_dvd
    obtain ⟨h1, rfl⟩ := hfg_dvd
    have hXq : X ^ q - 1 = f_bar ^ 2 * (h1 * (X - 1)) := by
      have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (cyclotomicPrime_mul_X_sub_one q)
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one] at hm
      change Φp * (X - 1) = X ^ q - 1 at hm
      rw [← hm, hfg]
      ring
    have hderiv := congrArg Polynomial.derivative hXq
    simp only [derivative_sub, derivative_one, sub_zero, derivative_mul, derivative_pow,
      derivative_X, mul_one, Nat.cast_ofNat, C_ofNat] at hderiv
    have hfdvd_deriv : f_bar ∣ C (q : ZMod p) * X ^ (q - 1) := by
      refine ⟨2 * f_bar.derivative * (h1 * (X - 1)) + f_bar * (h1 * (X - 1)).derivative, ?_⟩
      rw [hderiv]
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one]
      ring
    have hq_ne : (q : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
      exact hpq ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)
    have hfdvd_Xpow : f_bar ∣ X ^ (q - 1) := by
      obtain ⟨w, hw⟩ := hfdvd_deriv
      refine ⟨C ((q : ZMod p)⁻¹) * w, ?_⟩
      have := congrArg (C ((q : ZMod p)⁻¹) * ·) hw
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hq_ne, C_1, one_mul] at this
      rw [this]
      ring
    have hfdvd_X : f_bar ∣ X := hf_irred.prime.dvd_of_dvd_pow hfdvd_Xpow
    have hX_irred : Irreducible (X : (ZMod p)[X]) := irreducible_X
    obtain ⟨r, hr⟩ := hfdvd_X
    have hr_unit : IsUnit r := (hX_irred.isUnit_or_isUnit hr).resolve_left hf_irred.not_isUnit
    obtain ⟨r_inv, hr_inv⟩ := hr_unit.exists_right_inv
    have hX_dvd_f : (X : (ZMod p)[X]) ∣ f_bar :=
      ⟨r_inv, by rw [hr, mul_assoc, hr_inv, mul_one]⟩
    have hX_dvd_Xq : (X : (ZMod p)[X]) ∣ X ^ q - 1 :=
      hX_dvd_f.trans ⟨f_bar * (h1 * (X - 1)), by rw [hXq]; ring⟩
    obtain ⟨w, hw⟩ := hX_dvd_Xq
    have hev := congrArg (eval (0 : ZMod p)) hw
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, zero_mul,
      zero_pow hq.ne_zero, zero_sub] at hev
    exact neg_ne_zero.mpr (one_ne_zero (α := ZMod p)) hev
  -- Next prove `f_bar.natDegree = orderOf (p : ZMod q)`.
  have hdeg_eq : f_bar.natDegree = orderOf (p : ZMod q) := by
    have : Fact (Irreducible f_bar) := ⟨hf_irred⟩
    let F := AdjoinRoot f_bar
    let α : F := AdjoinRoot.root f_bar
    have hpb := AdjoinRoot.powerBasisAux' hf_monic
    have hcardF : Nat.card F = p ^ f_bar.natDegree := by
      rw [Nat.card_congr hpb.equivFun.toEquiv, Nat.card_pi]
      simp [ZMod.card]
    have hΦ_α : aeval α Φp = 0 := by
      rw [hfg, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    have hα_pow : α ^ q = 1 := by
      have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (cyclotomicPrime_mul_X_sub_one q)
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one] at hm
      change Φp * (X - 1) = X ^ q - 1 at hm
      have hev := congrArg (aeval α) hm
      simp only [map_mul, hΦ_α, zero_mul, map_sub, map_pow, aeval_X, map_one] at hev
      exact sub_eq_zero.mp hev.symm
    have hα_ne_one : α ≠ 1 := by
      intro h1
      rw [h1] at hΦ_α
      have hev1 : aeval (1 : F) Φp = (q : F) := by
        change aeval (1 : F) ((∑ t ∈ Finset.range q, X ^ t).map (Int.castRingHom (ZMod p))) = _
        simp [Polynomial.map_sum, map_sum]
      rw [hev1] at hΦ_α
      have hq_ne : (q : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
        exact hpq ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)
      have hqF : (q : F) = algebraMap (ZMod p) F (q : ZMod p) := by simp
      rw [hqF] at hΦ_α
      exact hq_ne ((RingHom.injective (algebraMap (ZMod p) F)) (by simpa using hΦ_α))
    have hord_α : orderOf α = q := orderOf_eq_prime hα_pow hα_ne_one
    have hpos_deg : 0 < f_bar.natDegree := by
      by_contra h0
      have hd0 : f_bar.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      have h1 : f_bar = 1 := eq_one_of_monic_natDegree_zero hf_monic hd0
      exact hf_irred.not_isUnit (h1 ▸ isUnit_one)
    have hfinF : Finite F := Nat.finite_of_card_ne_zero (by rw [hcardF]; exact (pow_pos hp.pos _).ne')
    let _ : Fintype F := Fintype.ofFinite F
    -- Lower bound: `orderOf (p : ZMod q) ≤ f_bar.natDegree`
    have hle_deg : orderOf (p : ZMod q) ≤ f_bar.natDegree := by
      have hα_ne0 : α ≠ 0 := by
        intro h0
        rw [h0, zero_pow hq.ne_zero] at hα_pow
        exact zero_ne_one hα_pow
      let u : Fˣ := Units.mk0 α hα_ne0
      have hord_u : orderOf u = q := by
        have h1 : orderOf u = orderOf (u : F) :=
          (orderOf_injective (Units.coeHom F) Units.val_injective u).symm
        rw [h1, Units.val_mk0, hord_α]
      have hdvd_units : q ∣ Nat.card Fˣ := by
        rw [← hord_u]
        exact orderOf_dvd_natCard u
      have hcard_units : Nat.card Fˣ = p ^ f_bar.natDegree - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardF]
      rw [hcard_units] at hdvd_units
      have hpow_p : (p : ZMod q) ^ f_bar.natDegree = 1 := by
        have hge : 1 ≤ p ^ f_bar.natDegree := Nat.one_le_pow _ _ hp.pos
        have h0 : ((p ^ f_bar.natDegree - 1 : ℕ) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_units
        rw [Nat.cast_sub hge, Nat.cast_one, Nat.cast_pow, sub_eq_zero] at h0
        exact h0
      have hkdvd : orderOf (p : ZMod q) ∣ f_bar.natDegree := orderOf_dvd_of_pow_eq_one hpow_p
      exact Nat.le_of_dvd hpos_deg hkdvd
    -- Upper bound: `f_bar.natDegree ≤ orderOf (p : ZMod q)`
    have hdeg_le : f_bar.natDegree ≤ orderOf (p : ZMod q) := by
      let k := orderOf (p : ZMod q)
      have hk_pos : 0 < k := orderOf_prime_zmod_pos hp hq hpq
      have hq_dvd_pk : q ∣ p ^ k - 1 := dvd_pow_orderOf_sub_one hp
      have hα_frob : α ^ (p ^ k) = α := by
        obtain ⟨t, ht⟩ := hq_dvd_pk
        have hge : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
        have hpk : p ^ k = q * t + 1 := by omega
        rw [hpk, pow_succ, pow_mul, hα_pow, one_pow, one_mul]
      have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
      have hall_frob : ∀ x : F, x ^ (p ^ k) = x := by
        intro x
        obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
        rw [← AdjoinRoot.aeval_eq]
        induction P using Polynomial.induction_on' with
        | add P₁ P₂ ih₁ ih₂ =>
          rw [map_add, add_pow_char_pow, ih₁, ih₂]
        | monomial n c =>
          rw [aeval_monomial, mul_pow, ← pow_mul, mul_comm n (p ^ k), pow_mul, hα_frob]
          have hc : (algebraMap (ZMod p) F c) ^ (p ^ k) = algebraMap (ZMod p) F c := by
            rw [← map_pow]
            congr 1
            clear hα_frob hq_dvd_pk hk_pos hle_deg
            induction k with
            | zero => simp
            | succ j ihj =>
              rw [pow_succ, pow_mul, ihj, ZMod.pow_card]
          rw [hc]
      let Q : F[X] := X ^ (p ^ k) - X
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      have hQ_deg : Q.natDegree = p ^ k := by
        have hlt : (X : F[X]).natDegree < (X ^ (p ^ k) : F[X]).natDegree := by
          simp [hpk_gt1]
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
      have hQ_ne0 : Q ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hQ_deg
        omega
      have hcard_le : Fintype.card F ≤ Q.natDegree := by
        have hsub : (Finset.univ : Finset F).val ≤ Q.roots := by
          rw [Multiset.le_iff_subset Finset.univ.nodup]
          intro x _
          rw [mem_roots hQ_ne0, IsRoot, eval_sub, eval_pow, eval_X, hall_frob x, sub_self]
        calc
          Fintype.card F = (Finset.univ : Finset F).val.card := rfl
          _ ≤ Q.roots.card := Multiset.card_le_card hsub
          _ ≤ Q.natDegree := card_roots' Q
      rw [hQ_deg, ← Nat.card_eq_fintype_card, hcardF] at hcard_le
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
    exact le_antisymm hdeg_le hle_deg
  exact ⟨f_bar, g_bar, hf_monic, hf_irred, hdeg_eq, hfg, hcop⟩

/-- Elementary Hensel lifting in `ℤ[X]`: lifts a coprime factorization `Φ_q ≡ f̄ * ḡ (mod p)`
with `f̄` monic of degree `k` to a factorization modulo `p^t` for every `t ≥ 1`. -/
theorem hensel_lift_int {p : ℕ} (hp : p.Prime) (H : ℤ[X])
    (f_bar g_bar : (ZMod p)[X]) (hf_monic : f_bar.Monic)
    (hfg : H.map (Int.castRingHom (ZMod p)) = f_bar * g_bar)
    (hcop : IsCoprime f_bar g_bar) :
    ∀ t : ℕ, 1 ≤ t →
      ∃ f g : ℤ[X],
        f.Monic ∧ f.natDegree = f_bar.natDegree ∧
        f.map (Int.castRingHom (ZMod p)) = f_bar ∧
        g.map (Int.castRingHom (ZMod p)) = g_bar ∧
        ∃ h : ℤ[X], H - f * g = C ((p : ℤ) ^ t) * h := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a_bar, b_bar, hab_bar⟩ := hcop
  let a : ℤ[X] := liftPolyZMod a_bar
  let b : ℤ[X] := liftPolyZMod b_bar
  have ha_map : a.map (Int.castRingHom (ZMod p)) = a_bar := liftPolyZMod_map a_bar
  have hb_map : b.map (Int.castRingHom (ZMod p)) = b_bar := liftPolyZMod_map b_bar
  intro t ht
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      let f₁ := liftMonicZMod f_bar
      let g₁ := liftPolyZMod g_bar
      have hf₁_map : f₁.map (Int.castRingHom (ZMod p)) = f_bar := liftMonicZMod_map hf_monic
      have hg₁_map : g₁.map (Int.castRingHom (ZMod p)) = g_bar := liftPolyZMod_map g_bar
      have hzero : (H - f₁ * g₁).map (Int.castRingHom (ZMod p)) = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hf₁_map, hg₁_map, hfg, sub_self]
      obtain ⟨h₁, hh₁⟩ := exists_eq_C_mul_of_map_zmod_eq_zero hzero
      refine ⟨f₁, g₁, liftMonicZMod_monic f_bar, liftMonicZMod_natDegree f_bar,
        hf₁_map, hg₁_map, h₁, ?_⟩
      simpa using hh₁
    · obtain ⟨f, g, hf_mon, hf_deg, hf_map, hg_map, h, hh⟩ := ih (by omega)
      let q₀ : ℤ[X] := (b * h) /ₘ f
      let u : ℤ[X] := (b * h) %ₘ f
      let v : ℤ[X] := a * h + q₀ * g
      have hdiv : u + f * q₀ = b * h := modByMonic_add_div (b * h) f
      have hu_lt : u.degree < f.degree := by
        by_cases hf1 : f.degree = 0
        · have hf_deg0 : f.natDegree = 0 :=
            natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hf1)
          have hf_eq1 : f = 1 := eq_one_of_monic_natDegree_zero hf_mon hf_deg0
          have hu0 : u = 0 := by
            change (b * h) %ₘ f = 0
            rw [hf_eq1, modByMonic_one]
          rw [hu0, degree_zero, hf1]
          exact WithBot.bot_lt_coe 0
        · exact degree_modByMonic_lt (b * h) hf_mon
      let f' : ℤ[X] := f + C ((p : ℤ) ^ n) * u
      let g' : ℤ[X] := g + C ((p : ℤ) ^ n) * v
      have hpu_lt : (C ((p : ℤ) ^ n) * u).degree < f.degree := by
        calc
          (C ((p : ℤ) ^ n) * u).degree ≤ (C ((p : ℤ) ^ n)).degree + u.degree := degree_mul_le _ _
          _ ≤ 0 + u.degree := add_le_add degree_C_le le_rfl
          _ = u.degree := zero_add _
          _ < f.degree := hu_lt
      have hf'_mon : f'.Monic := hf_mon.add_of_left hpu_lt
      have hf'_deg : f'.natDegree = f_bar.natDegree := by
        rw [natDegree_add_eq_left_of_degree_lt hpu_lt, hf_deg]
      have hpn_zero : (Int.castRingHom (ZMod p)) ((p : ℤ) ^ n) = 0 := by
        rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow hn0]
      have hf'_map : f'.map (Int.castRingHom (ZMod p)) = f_bar := by
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hpn_zero, map_zero,
          zero_mul, add_zero, hf_map]
      have hg'_map : g'.map (Int.castRingHom (ZMod p)) = g_bar := by
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hpn_zero, map_zero,
          zero_mul, add_zero, hg_map]
      have hres_mod : (h - f * v - g * u).map (Int.castRingHom (ZMod p)) = 0 := by
        have hlin : f * v + g * u = (a * f + b * g) * h := by
          have : u = b * h - f * q₀ := eq_sub_of_add_eq hdiv
          rw [this]
          dsimp [v]
          ring
        have heq : h - f * v - g * u = (1 - (a * f + b * g)) * h := by
          linear_combination -hlin
        rw [heq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
          Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
          ha_map, hb_map, hf_map, hg_map, hab_bar, sub_self, zero_mul]
      obtain ⟨r, hr⟩ := exists_eq_C_mul_of_map_zmod_eq_zero hres_mod
      refine ⟨f', g', hf'_mon, hf'_deg, hf'_map, hg'_map,
        r - C ((p : ℤ) ^ (n - 1)) * (u * v), ?_⟩
      have h2n : (p : ℤ) ^ n * (p : ℤ) ^ n = (p : ℤ) ^ (n + 1) * (p : ℤ) ^ (n - 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hpow_succ : (p : ℤ) ^ (n + 1) = (p : ℤ) ^ n * (p : ℤ) := pow_succ (p : ℤ) n
      calc
        H - f' * g'
          = (H - f * g) - C ((p : ℤ) ^ n) * (f * v + g * u) -
              C ((p : ℤ) ^ n * (p : ℤ) ^ n) * (u * v) := by
            dsimp [f', g']
            rw [map_mul]
            ring
        _ = C ((p : ℤ) ^ n) * (h - f * v - g * u) -
              C ((p : ℤ) ^ (n + 1) * (p : ℤ) ^ (n - 1)) * (u * v) := by
            rw [hh, h2n]
            ring
        _ = C ((p : ℤ) ^ n) * (C (p : ℤ) * r) -
              C ((p : ℤ) ^ (n + 1)) * (C ((p : ℤ) ^ (n - 1)) * (u * v)) := by
            rw [hr, map_mul]
            ring
        _ = C ((p : ℤ) ^ (n + 1)) * (r - C ((p : ℤ) ^ (n - 1)) * (u * v)) := by
            rw [hpow_succ, map_mul]
            ring

/-- Data bundling a Galois ring `R = AdjoinRoot f` over `ZMod (p ^ m)` together with all structural
properties needed for the Property-D semidirect product construction. -/
structure GaloisRingData (p q m : ℕ) where
  hm_ne : m ≠ 0
  poly : (ZMod (p ^ m))[X]
  poly_monic : poly.Monic
  poly_deg : poly.natDegree = orderOf (p : ZMod q)
  f_bar : (ZMod p)[X]
  f_bar_monic : f_bar.Monic
  f_bar_irred : Irreducible f_bar
  f_bar_deg : f_bar.natDegree = orderOf (p : ZMod q)
  poly_mod_p : poly.map (ZMod.castHom (dvd_pow_self p hm_ne) (ZMod p)) = f_bar
  poly_dvd_cyclotomic : poly ∣ (cyclotomicPrime q).map (Int.castRingHom (ZMod (p ^ m)))

/-- Existence of `GaloisRingData p q m` for distinct primes `p ≠ q` and `m ≥ 1`. -/
theorem exists_galoisRingData {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : 1 ≤ m) : Nonempty (GaloisRingData p q m) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm0 : m ≠ 0 := by omega
  have hpm_gt1 : 1 < p ^ m := one_lt_pow₀ hp.one_lt hm0
  have : Nontrivial (ZMod (p ^ m)) := ZMod.nontrivial_iff.mpr hpm_gt1.ne'
  obtain ⟨f_bar, g_bar, hf_mon, hf_irred, hf_deg, hfg, hcop⟩ :=
    exists_irred_factor_cyclotomicPrime hp hq hpq
  obtain ⟨fZ, gZ, hfZ_mon, hfZ_deg, hfZ_map, _, hZ, hhZ⟩ :=
    hensel_lift_int hp (cyclotomicPrime q) f_bar g_bar hf_mon hfg hcop m hm
  let red_pm : ℤ →+* ZMod (p ^ m) := Int.castRingHom (ZMod (p ^ m))
  let f : (ZMod (p ^ m))[X] := fZ.map red_pm
  let g : (ZMod (p ^ m))[X] := gZ.map red_pm
  have hf_mon' : f.Monic := hfZ_mon.map red_pm
  have hf_deg' : f.natDegree = orderOf (p : ZMod q) := by
    rw [hfZ_mon.natDegree_map red_pm, hfZ_deg, hf_deg]
  have hcast_comp : (ZMod.castHom (dvd_pow_self p hm0) (ZMod p)).comp red_pm =
      Int.castRingHom (ZMod p) := by
    ext
    simp [red_pm]
  have hf_mod_p : f.map (ZMod.castHom (dvd_pow_self p hm0) (ZMod p)) = f_bar := by
    rw [Polynomial.map_map, hcast_comp, hfZ_map]
  have hdvd : f ∣ (cyclotomicPrime q).map red_pm := by
    refine ⟨g, ?_⟩
    have hzero : (cyclotomicPrime q - fZ * gZ).map red_pm = 0 := by
      rw [hhZ, Polynomial.map_mul, Polynomial.map_C]
      have hpm0 : red_pm ((p : ℤ) ^ m) = 0 := by
        rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
      rw [hpm0, map_zero, zero_mul]
    rw [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at hzero
    exact hzero
  exact ⟨⟨hm0, f, hf_mon', hf_deg', f_bar, hf_mon, hf_irred, hf_deg, hf_mod_p, hdvd⟩⟩

section GaloisRingTheory

variable {p q m : ℕ}

/-- The underlying Galois ring `R = AdjoinRoot D.poly`. -/
abbrev GaloisRing (D : GaloisRingData p q m) := AdjoinRoot D.poly

/-- The distinguished `q`-th root of unity `α = AdjoinRoot.root D.poly`. -/
noncomputable abbrev galoisRoot (D : GaloisRingData p q m) : GaloisRing D :=
  AdjoinRoot.root D.poly

theorem galoisRing_p_pow_eq_zero (D : GaloisRingData p q m) :
    ((p : GaloisRing D) ^ m) = 0 := by
  have h0 : ((p ^ m : ℕ) : ZMod (p ^ m)) = 0 := ZMod.natCast_self (p ^ m)
  rw [← Nat.cast_pow, ← map_natCast (AdjoinRoot.of D.poly) (p ^ m), h0, map_zero]

theorem galoisRing_card (D : GaloisRingData p q m) (hp : p.Prime) :
    Nat.card (GaloisRing D) = p ^ (m * orderOf (p : ZMod q)) := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  let pb := AdjoinRoot.powerBasisAux' D.poly_monic
  rw [Nat.card_congr pb.equivFun.toEquiv, Nat.card_pi]
  simp [ZMod.card, D.poly_deg, pow_mul]

theorem galoisRoot_sum_eq_zero (D : GaloisRingData p q m) :
    ∑ t ∈ Finset.range q, (galoisRoot D) ^ t = 0 := by
  obtain ⟨g, hg⟩ := D.poly_dvd_cyclotomic
  have hev := congrArg (aeval (galoisRoot D)) hg
  rw [map_mul, AdjoinRoot.aeval_eq (f := D.poly) (p := D.poly), AdjoinRoot.mk_self, zero_mul] at hev
  have hsum : aeval (galoisRoot D) ((cyclotomicPrime q).map (Int.castRingHom (ZMod (p ^ m)))) =
      ∑ t ∈ Finset.range q, (galoisRoot D) ^ t := by
    unfold cyclotomicPrime
    simp [Polynomial.map_sum, map_sum]
  rw [← hsum, hev]

theorem galoisRoot_pow_eq_one (D : GaloisRingData p q m) :
    (galoisRoot D) ^ q = 1 := by
  have hsum := galoisRoot_sum_eq_zero D
  have hgeom := geom_sum_mul (galoisRoot D) q
  rw [hsum, zero_mul] at hgeom
  exact sub_eq_zero.mp hgeom.symm

/-- Reduction modulo `p` from `GaloisRing D` to the residue field `AdjoinRoot D.f_bar`. -/
noncomputable def galoisModP (D : GaloisRingData p q m) :
    GaloisRing D →+* AdjoinRoot D.f_bar := by
  let red : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p D.hm_ne) (ZMod p)
  let base : ZMod (p ^ m) →+* AdjoinRoot D.f_bar := (AdjoinRoot.of D.f_bar).comp red
  refine AdjoinRoot.lift base (AdjoinRoot.root D.f_bar) ?_
  have h1 : eval₂ base (AdjoinRoot.root D.f_bar) D.poly =
      aeval (AdjoinRoot.root D.f_bar) (D.poly.map red) := by
    rw [aeval_def, eval₂_map]
    rfl
  rw [h1, D.poly_mod_p, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

theorem galoisModP_root (D : GaloisRingData p q m) :
    galoisModP D (galoisRoot D) = AdjoinRoot.root D.f_bar := by
  simp [galoisModP, galoisRoot]

theorem galoisModP_of (D : GaloisRingData p q m) (c : ZMod (p ^ m)) :
    galoisModP D (AdjoinRoot.of D.poly c) =
      AdjoinRoot.of D.f_bar (ZMod.castHom (dvd_pow_self p D.hm_ne) (ZMod p) c) := by
  simp [galoisModP]

theorem galoisModP_surjective (D : GaloisRingData p q m) (hp : p.Prime) :
    Function.Surjective (galoisModP D) := by
  intro y
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
  have : NeZero p := ⟨hp.ne_zero⟩
  let red : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p D.hm_ne) (ZMod p)
  let Q : (ZMod (p ^ m))[X] := (liftPolyZMod P).map (Int.castRingHom (ZMod (p ^ m)))
  have hQ_map : Q.map red = P := by
    have hcomp : red.comp (Int.castRingHom (ZMod (p ^ m))) = Int.castRingHom (ZMod p) := by
      ext; simp [red]
    rw [Polynomial.map_map, hcomp, liftPolyZMod_map]
  refine ⟨AdjoinRoot.mk D.poly Q, ?_⟩
  unfold galoisModP
  rw [AdjoinRoot.lift_mk]
  have h1 : eval₂ ((AdjoinRoot.of D.f_bar).comp red) (AdjoinRoot.root D.f_bar) Q =
      aeval (AdjoinRoot.root D.f_bar) (Q.map red) := by
    rw [aeval_def]
    exact (eval₂_map red (AdjoinRoot.of D.f_bar) (AdjoinRoot.root D.f_bar)).symm
  rw [h1, hQ_map, AdjoinRoot.aeval_eq]

theorem galoisRoot_ne_one (D : GaloisRingData p q m) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    galoisRoot D ≠ 1 := by
  intro h1
  have hsum := galoisRoot_sum_eq_zero D
  rw [h1] at hsum
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hmod := congrArg (galoisModP D) hsum
  rw [map_natCast, map_zero] at hmod
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible D.f_bar) := ⟨D.f_bar_irred⟩
  have hq_ne : (q : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hpq ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)
  have hqF : (q : AdjoinRoot D.f_bar) = algebraMap (ZMod p) (AdjoinRoot D.f_bar) (q : ZMod p) := by
    simp
  rw [hqF] at hmod
  exact hq_ne ((RingHom.injective (algebraMap (ZMod p) (AdjoinRoot D.f_bar))) (by simpa using hmod))

/-- Coordinate characterization of `galoisModP` with respect to the power basis. -/
theorem galoisModP_eq_zero_iff (D : GaloisRingData p q m) (hp : p.Prime) (x : GaloisRing D) :
    galoisModP D x = 0 ↔ x ∈ Ideal.span {(p : GaloisRing D)} := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  let red : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p D.hm_ne) (ZMod p)
  constructor
  · intro hx0
    let pb := AdjoinRoot.powerBasis' D.poly_monic
    let pb_bar := AdjoinRoot.powerBasis' D.f_bar_monic
    have hx_sum : x = ∑ i : Fin D.poly.natDegree,
        AdjoinRoot.of D.poly (pb.basis.repr x i) * (galoisRoot D) ^ (i : ℕ) := by
      conv_lhs => rw [← pb.basis.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, pb.basis_eq_pow i]
      rfl
    have hdeg_eq : pb.dim = pb_bar.dim := D.poly_deg.trans D.f_bar_deg.symm
    let eFin : Fin pb.dim ≃ Fin pb_bar.dim := finCongr hdeg_eq
    have hmap_sum : ∑ i : Fin pb.dim,
        (red (pb.basis.repr x i)) • pb_bar.basis (eFin i) = 0 := by
      have h0 : galoisModP D x = 0 := hx0
      rw [hx_sum, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, pb_bar.basis_eq_pow, map_mul, map_pow, galoisModP_of, galoisModP_root]
      rfl
    have hcoeff0 : ∀ i : Fin pb.dim, red (pb.basis.repr x i) = 0 := by
      intro i
      have hlin := Fintype.linearIndependent_iff.mp pb_bar.basis.linearIndependent
        (fun j : Fin pb_bar.dim => red (pb.basis.repr x (eFin.symm j)))
      have hsum' : ∑ j : Fin pb_bar.dim,
          red (pb.basis.repr x (eFin.symm j)) • pb_bar.basis j = 0 := by
        rw [← Equiv.sum_comp eFin, ← hmap_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eFin.symm_apply_apply]
      have hres := hlin hsum' (eFin i)
      rwa [eFin.symm_apply_apply] at hres
    have hcoeff_dvd : ∀ i : Fin D.poly.natDegree,
        ∃ c : ZMod (p ^ m), pb.basis.repr x i = (p : ZMod (p ^ m)) * c := by
      intro i
      have hri : red (pb.basis.repr x i) = 0 := hcoeff0 i
      have hval_cast : ((pb.basis.repr x i).val : ZMod p) = 0 := by
        have hv : ((pb.basis.repr x i).val : ZMod (p ^ m)) = pb.basis.repr x i :=
          ZMod.natCast_zmod_val _
        have := congrArg red hv
        rw [map_natCast, hri] at this
        exact this
      have hpdvd : p ∣ (pb.basis.repr x i).val := (ZMod.natCast_eq_zero_iff _ _).mp hval_cast
      obtain ⟨d, hd⟩ := hpdvd
      refine ⟨(d : ZMod (p ^ m)), ?_⟩
      have hv : ((pb.basis.repr x i).val : ZMod (p ^ m)) = pb.basis.repr x i :=
        ZMod.natCast_zmod_val _
      rw [← hv, hd, Nat.cast_mul]
    choose c hc using hcoeff_dvd
    rw [Ideal.mem_span_singleton]
    refine ⟨∑ i : Fin D.poly.natDegree, AdjoinRoot.of D.poly (c i) * (galoisRoot D) ^ (i : ℕ), ?_⟩
    rw [hx_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, map_mul, map_natCast, mul_assoc]
  · intro hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, map_natCast]
    have hp0 : (p : AdjoinRoot D.f_bar) = 0 := by
      rw [← map_natCast (AdjoinRoot.of D.f_bar) p, ZMod.natCast_self, map_zero]
    rw [hp0, zero_mul]

/-- Every element of `GaloisRing D` outside the maximal ideal `(p)` is a unit. -/
theorem galoisRing_isUnit_of_not_mem_span_p (D : GaloisRingData p q m) (hp : p.Prime)
    {u : GaloisRing D} (hu : u ∉ Ideal.span {(p : GaloisRing D)}) :
    IsUnit u := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible D.f_bar) := ⟨D.f_bar_irred⟩
  have hπu : galoisModP D u ≠ 0 := by
    intro h0
    exact hu ((galoisModP_eq_zero_iff D hp u).mp h0)
  obtain ⟨v, hv⟩ := galoisModP_surjective D hp (galoisModP D u)⁻¹
  let y : GaloisRing D := 1 - u * v
  have hy0 : galoisModP D y = 0 := by
    simp [y, map_sub, map_one, map_mul, hv, mul_inv_cancel₀ hπu]
  have hy_mem : y ∈ Ideal.span {(p : GaloisRing D)} :=
    (galoisModP_eq_zero_iff D hp y).mp hy0
  rw [Ideal.mem_span_singleton] at hy_mem
  obtain ⟨w, hw⟩ := hy_mem
  have hym : y ^ m = 0 := by
    rw [hw, mul_pow, galoisRing_p_pow_eq_zero D, zero_mul]
  have hinv : u * (v * ∑ j ∈ Finset.range m, y ^ j) = 1 := by
    have h1 : u * v = 1 - y := by dsimp [y]; ring
    have hgeom : (1 - y) * ∑ j ∈ Finset.range m, y ^ j = 1 - y ^ m := by
      have := geom_sum_mul y m
      linear_combination -this
    calc
      u * (v * ∑ j ∈ Finset.range m, y ^ j)
        = (u * v) * ∑ j ∈ Finset.range m, y ^ j := by ring
      _ = (1 - y) * ∑ j ∈ Finset.range m, y ^ j := by rw [h1]
      _ = 1 - y ^ m := hgeom
      _ = 1 := by rw [hym, sub_zero]
  exact isUnit_iff_exists_inv.mpr ⟨_, hinv⟩

/-- Every nonzero element of `GaloisRing D` has the form `p ^ s * u` for some `s < m` and unit `u`. -/
theorem galoisRing_exists_p_pow_mul_unit (D : GaloisRingData p q m) (hp : p.Prime)
    {x : GaloisRing D} (hx : x ≠ 0) :
    ∃ s < m, ∃ u : GaloisRing D, IsUnit u ∧ x = (p : GaloisRing D) ^ s * u := by
  classical
  let S : Finset ℕ := (Finset.range (m + 1)).filter
    (fun s => x ∈ Ideal.span {(p : GaloisRing D) ^ s})
  have h0S : 0 ∈ S := by
    simp [S]
  have hne : S.Nonempty := ⟨0, h0S⟩
  let s := S.max' hne
  have hsS : s ∈ S := Finset.max'_mem S hne
  rw [Finset.mem_filter, Finset.mem_range] at hsS
  have hs_le : s ≤ m := Nat.lt_succ_iff.mp hsS.1
  have hs_ne : s ≠ m := by
    intro heq
    have hmem : x ∈ Ideal.span {(p : GaloisRing D) ^ m} := by
      have := hsS.2
      rwa [heq] at this
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨w, hw⟩ := hmem
    rw [galoisRing_p_pow_eq_zero D, zero_mul] at hw
    exact hx hw
  have hs_lt : s < m := lt_of_le_of_ne hs_le hs_ne
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hsS.2
  have hu_not_p : u ∉ Ideal.span {(p : GaloisRing D)} := by
    intro hup
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hup
    have hmem_succ : x ∈ Ideal.span {(p : GaloisRing D) ^ (s + 1)} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨w, by rw [hu, hw, pow_succ]; ring⟩
    have hs1S : s + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hmem_succ⟩
    have hle := Finset.le_max' S (s + 1) hs1S
    omega
  exact ⟨s, hs_lt, u, galoisRing_isUnit_of_not_mem_span_p D hp hu_not_p, hu⟩

/-- Every ideal of `GaloisRing D` equals `Ideal.span {(p : GaloisRing D) ^ s}` for some `s ≤ m`. -/
theorem galoisRing_ideal_eq_span_p_pow (D : GaloisRingData p q m) (hp : p.Prime)
    (I : Ideal (GaloisRing D)) :
    ∃ s ≤ m, I = Ideal.span {(p : GaloisRing D) ^ s} := by
  classical
  by_cases hI0 : I = ⊥
  · refine ⟨m, le_rfl, ?_⟩
    rw [hI0, galoisRing_p_pow_eq_zero D, Ideal.span_singleton_zero]
  · let S : Finset ℕ := (Finset.range m).filter
      (fun s => ∃ u : GaloisRing D, IsUnit u ∧ (p : GaloisRing D) ^ s * u ∈ I)
    have hne : S.Nonempty := by
      have hex : ∃ x ∈ I, x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hI0
        refine le_antisymm (fun x hx => ?_) bot_le
        rw [Submodule.mem_bot]
        exact hall x hx
      obtain ⟨x, hxI, hx0⟩ := hex
      obtain ⟨s, hs, u, hu, rfl⟩ := galoisRing_exists_p_pow_mul_unit D hp hx0
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, u, hu, hxI⟩⟩
    let s := S.min' hne
    have hsS : s ∈ S := Finset.min'_mem S hne
    rw [Finset.mem_filter, Finset.mem_range] at hsS
    obtain ⟨u, hu, hmem⟩ := hsS.2
    refine ⟨s, hsS.1.le, le_antisymm ?_ ?_⟩
    · intro x hxI
      by_cases hx0 : x = 0
      · rw [hx0]; exact Submodule.zero_mem _
      · obtain ⟨t, ht, v, hv, rfl⟩ := galoisRing_exists_p_pow_mul_unit D hp hx0
        have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, v, hv, hxI⟩
        have hst : s ≤ t := Finset.min'_le S t htS
        rw [Ideal.mem_span_singleton]
        refine ⟨(p : GaloisRing D) ^ (t - s) * v, ?_⟩
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hst]
    · rw [Ideal.span_singleton_le_iff_mem]
      obtain ⟨u_inv, hu_inv⟩ := hu.exists_right_inv
      have hps : (p : GaloisRing D) ^ s = ((p : GaloisRing D) ^ s * u) * u_inv := by
        rw [mul_assoc, hu_inv, mul_one]
      rw [hps]
      exact I.mul_mem_right u_inv hmem

/-- Cardinality of the principal ideal `(p ^ s)` in `GaloisRing D` is `p ^ ((m - s) * k)`. -/
theorem galoisRing_card_span_p_pow (D : GaloisRingData p q m) (hp : p.Prime)
    {s : ℕ} (hs : s ≤ m) :
    Nat.card (Ideal.span {(p : GaloisRing D) ^ s}) =
      p ^ ((m - s) * orderOf (p : ZMod q)) := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have : NeZero (p ^ (m - s)) := ⟨(pow_pos hp.pos (m - s)).ne'⟩
  let pb := AdjoinRoot.powerBasisAux' D.poly_monic
  let toIdeal : (Fin D.poly.natDegree → ZMod (p ^ (m - s))) →
      Ideal.span {(p : GaloisRing D) ^ s} := fun f =>
    ⟨(p : GaloisRing D) ^ s * pb.equivFun.symm (fun i => ((f i).val : ZMod (p ^ m))),
      Ideal.mem_span_singleton.mpr ⟨_, rfl⟩⟩
  have hbij : Function.Bijective toIdeal := by
    constructor
    · intro f₁ f₂ heq
      have hval : (p : GaloisRing D) ^ s * pb.equivFun.symm (fun i => ((f₁ i).val : ZMod (p ^ m))) =
          (p : GaloisRing D) ^ s * pb.equivFun.symm (fun i => ((f₂ i).val : ZMod (p ^ m))) :=
        congrArg Subtype.val heq
      have hrepr : ∀ f : Fin D.poly.natDegree → ZMod (p ^ (m - s)), ∀ i,
          pb.repr ((p : GaloisRing D) ^ s * pb.equivFun.symm (fun j => ((f j).val : ZMod (p ^ m)))) i =
            ((p ^ s * (f i).val : ℕ) : ZMod (p ^ m)) := by
        intro f i
        have hsmul : (p : GaloisRing D) ^ s *
            pb.equivFun.symm (fun j => ((f j).val : ZMod (p ^ m))) =
            ((p ^ s : ℕ) : ZMod (p ^ m)) •
              pb.equivFun.symm (fun j => ((f j).val : ZMod (p ^ m))) := by
          rw [Algebra.smul_def]
          simp [Nat.cast_pow]
        rw [hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        change ((p ^ s : ℕ) : ZMod (p ^ m)) *
          (pb.equivFun (pb.equivFun.symm (fun j => ((f j).val : ZMod (p ^ m)))) i) = _
        rw [LinearEquiv.apply_symm_apply, Nat.cast_mul]
      funext i
      have hi := congrArg (fun x => pb.repr x i) hval
      rw [hrepr f₁ i, hrepr f₂ i] at hi
      have hlt1 : p ^ s * (f₁ i).val < p ^ m := by
        calc
          p ^ s * (f₁ i).val < p ^ s * p ^ (m - s) :=
            Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (f₁ i)) (pow_pos hp.pos s)
          _ = p ^ m := by rw [← pow_add, Nat.add_sub_of_le hs]
      have hlt2 : p ^ s * (f₂ i).val < p ^ m := by
        calc
          p ^ s * (f₂ i).val < p ^ s * p ^ (m - s) :=
            Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (f₂ i)) (pow_pos hp.pos s)
          _ = p ^ m := by rw [← pow_add, Nat.add_sub_of_le hs]
      have hval_eq : p ^ s * (f₁ i).val = p ^ s * (f₂ i).val := by
        have h1 := congrArg ZMod.val hi
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h1
      have hv_eq : (f₁ i).val = (f₂ i).val :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s) hval_eq
      exact ZMod.val_injective _ hv_eq
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      refine ⟨fun i => (((pb.repr y i).val % p ^ (m - s) : ℕ) : ZMod (p ^ (m - s))), ?_⟩
      apply Subtype.ext
      apply pb.equivFun.injective
      funext i
      have hsmul : ∀ z : GaloisRing D,
          pb.equivFun ((p : GaloisRing D) ^ s * z) i =
            ((p ^ s : ℕ) : ZMod (p ^ m)) * pb.equivFun z i := by
        intro z
        have : (p : GaloisRing D) ^ s * z = ((p ^ s : ℕ) : ZMod (p ^ m)) • z := by
          rw [Algebra.smul_def]; simp [Nat.cast_pow]
        rw [this, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsmul, hsmul, LinearEquiv.apply_symm_apply]
      have hmod_lt : (pb.repr y i).val % p ^ (m - s) < p ^ (m - s) :=
        Nat.mod_lt _ (pow_pos hp.pos _)
      rw [ZMod.val_natCast_of_lt hmod_lt]
      have hv : pb.equivFun y i = ((pb.repr y i).val : ZMod (p ^ m)) :=
        (ZMod.natCast_zmod_val _).symm
      rw [hv]
      set a := (pb.repr y i).val
      have hdiv : p ^ (m - s) * (a / p ^ (m - s)) + a % p ^ (m - s) = a :=
        Nat.div_add_mod a (p ^ (m - s))
      have hpm : ((p ^ m : ℕ) : ZMod (p ^ m)) = 0 := ZMod.natCast_self (p ^ m)
      have hps_mul : ((p ^ s : ℕ) : ZMod (p ^ m)) * ((p ^ (m - s) : ℕ) : ZMod (p ^ m)) = 0 := by
        rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hs, hpm]
      calc
        ((p ^ s : ℕ) : ZMod (p ^ m)) * ((a % p ^ (m - s) : ℕ) : ZMod (p ^ m))
          = ((p ^ s : ℕ) : ZMod (p ^ m)) * ((p ^ (m - s) : ℕ) : ZMod (p ^ m)) *
              ((a / p ^ (m - s) : ℕ) : ZMod (p ^ m)) +
            ((p ^ s : ℕ) : ZMod (p ^ m)) * ((a % p ^ (m - s) : ℕ) : ZMod (p ^ m)) := by
              rw [hps_mul, zero_mul, zero_add]
        _ = ((p ^ s : ℕ) : ZMod (p ^ m)) *
              (((p ^ (m - s) * (a / p ^ (m - s)) + a % p ^ (m - s) : ℕ) : ZMod (p ^ m))) := by
              push_cast; ring
        _ = ((p ^ s : ℕ) : ZMod (p ^ m)) * (a : ZMod (p ^ m)) := by rw [hdiv]
  rw [← Nat.card_congr (Equiv.ofBijective toIdeal hbij), Nat.card_pi]
  simp [ZMod.card, D.poly_deg, pow_mul]

/-- Any additive subgroup of `GaloisRing D` closed under multiplication by `galoisRoot D` is an
ideal of `GaloisRing D`. -/
theorem galoisRing_addSubgroup_is_ideal (D : GaloisRingData p q m) (hp : p.Prime)
    (U : AddSubgroup (GaloisRing D))
    (hinv : ∀ x ∈ U, galoisRoot D * x ∈ U) :
    ∃ I : Ideal (GaloisRing D), I.toAddSubgroup = U := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hpow : ∀ n : ℕ, ∀ x ∈ U, (galoisRoot D) ^ n * x ∈ U := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ', mul_assoc]
      exact hinv _ (ih x hx)
  have hmul : ∀ r : GaloisRing D, ∀ x ∈ U, r * x ∈ U := by
    intro r x hx
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective r
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [map_add, add_mul]
      exact U.add_mem ih₁ ih₂
    | monomial n c =>
      have hmk : AdjoinRoot.mk D.poly (monomial n c) =
          AdjoinRoot.of D.poly c * (galoisRoot D) ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk, mul_assoc]
      have hcz : AdjoinRoot.of D.poly c = ((c.val : ℕ) : GaloisRing D) := by
        rw [← map_natCast (AdjoinRoot.of D.poly) c.val, ZMod.natCast_zmod_val]
      rw [hcz, ← nsmul_eq_mul]
      exact U.nsmul_mem (hpow n x hx) c.val
  refine ⟨{
    carrier := U
    add_mem' := U.add_mem'
    zero_mem' := U.zero_mem'
    smul_mem' := fun r x hx => hmul r x hx
  }, rfl⟩

end GaloisRingTheory

end PropertyD
