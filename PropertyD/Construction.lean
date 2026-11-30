module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.Nat.Factorization.Basic
public import PropertyD.Defs
public import PropertyD.GaloisRing

/-!
# Constructive Resolution of Das Problem 7.1 (Sufficiency)

Given any positive integer `n` satisfying `PazderskiCondition n` — i.e., there exist distinct
primes `p, q ∣ n` and `1 ≤ k₀ ≤ v_p(n)` with `q ∣ p^{k₀} - 1` — this module constructs an
explicit finite non-cyclic (in fact non-abelian) group `G` of order `n` having property `D`.

Writing `a = v_p(n)`, `b = v_q(n)`, `k = orderOf (p : ZMod q) ≤ a`, `a = m * k + r` (`0 ≤ r < k`,
`m ≥ 1`), and `s = n / (p^a q^b)` (coprime to `p^a q^b`), the group is
`G(n) = ((ZMod (p^r) × GR(p^m, k)) ⋊ C_{q^b}) × C_s`,
where the generator of `C_{q^b}` acts trivially on `ZMod (p^r)` and by multiplication by the
primitive `q`-th root of unity `galoisRoot D` on the Galois ring `GR(p^m, k)`.
-/

set_option autoImplicit false

@[expose] public section

namespace PropertyD

section CyclicZMod

/-- `Multiplicative (ZMod n)` is cyclic for every `n ≥ 1`. -/
theorem isCyclic_multiplicative_zmod (n : ℕ) [NeZero n] :
    IsCyclic (Multiplicative (ZMod n)) := by
  refine ⟨Multiplicative.ofAdd (1 : ZMod n), fun x => ?_⟩
  refine ⟨((Multiplicative.toAdd x).val : ℤ), ?_⟩
  change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod n)) = x
  simp

theorem nat_card_multiplicative_zmod (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

end CyclicZMod

section SemidirectConstruction

variable {p q a b : ℕ}

/-- Helper: if `ψ ^ q = 1`, then `ψ ^ x = ψ ^ y` whenever `x ≡ y [MOD q]`. -/
private theorem pow_eq_pow_of_modEq {M : Type*} [Monoid M] {ψ : M} {q : ℕ}
    (hψ : ψ ^ q = 1) {x y : ℕ} (h : x ≡ y [MOD q]) : ψ ^ x = ψ ^ y := by
  have hmod : ∀ n : ℕ, ψ ^ n = ψ ^ (n % q) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n q]
    rw [pow_add, pow_mul, hψ, one_pow, one_mul]
  rw [hmod x, hmod y, h]

/-- The core `p^a * q^b` semidirect product `H = (ZMod (p^r) × GR(p^m, k)) ⋊ C_{q^b}` is a finite
non-abelian (hence non-cyclic) group of order `p^a * q^b` with property `D`. -/
theorem exists_nonabelian_propertyD_prime_power_pair
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hk_le : orderOf (p : ZMod q) ≤ a) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H),
      Nat.card H = p ^ a * q ^ b ∧ HasPropertyD H ∧ ¬ IsCyclic H := by
  let k := orderOf (p : ZMod q)
  have hk_pos : 0 < k := orderOf_prime_zmod_pos hp hq hpq
  let m := a / k
  let r := a % k
  have hm_ge1 : 1 ≤ m := (Nat.le_div_iff_mul_le hk_pos).mpr (by simpa using hk_le)
  have hr_lt : r < k := Nat.mod_lt a hk_pos
  have ha_eq : m * k + r = a := by
    dsimp [m, r]
    rw [mul_comm]
    exact Nat.div_add_mod a k
  have hm_le_a : m ≤ a := by
    calc
      m = m * 1 := (mul_one m).symm
      _ ≤ m * k := Nat.mul_le_mul_left m hk_pos
      _ ≤ m * k + r := Nat.le_add_right _ _
      _ = a := ha_eq
  have hr_le_a : r ≤ a := by omega
  obtain ⟨D⟩ := exists_galoisRingData hp hq hpq hm_ge1
  let R := GaloisRing D
  let α : R := galoisRoot D
  have : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have : NeZero (q ^ b) := ⟨(pow_pos hq.pos b).ne'⟩
  have hcardR : Nat.card R = p ^ (m * k) := galoisRing_card D hp
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact (pow_pos hp.pos _).ne')
  let P := Multiplicative (ZMod (p ^ r) × R)
  let Q := Multiplicative (ZMod (q ^ b))
  have hcardP : Nat.card P = p ^ a := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card,
      hcardR, ← pow_add, add_comm, ha_eq]
  have hcardQ : Nat.card Q = q ^ b := nat_card_multiplicative_zmod (q ^ b)
  -- Define the order-`q` automorphism `ψ : MulAut P` acting as `(u, v) ↦ (u, α * v)`.
  have hα_pow : α ^ q = 1 := galoisRoot_pow_eq_one D
  have hα_sum : ∑ t ∈ Finset.range q, α ^ t = 0 := galoisRoot_sum_eq_zero D
  have hα_ne1 : α ≠ 1 := galoisRoot_ne_one D hp hq hpq
  have hα_mul_inv : α * α ^ (q - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hq.one_lt.le, hα_pow]
  have hα_inv_mul : α ^ (q - 1) * α = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hq.one_lt.le, hα_pow]
  let ψ : MulAut P :=
    { toFun := fun x =>
        Multiplicative.ofAdd ((Multiplicative.toAdd x).1, α * (Multiplicative.toAdd x).2)
      invFun := fun x =>
        Multiplicative.ofAdd ((Multiplicative.toAdd x).1, α ^ (q - 1) * (Multiplicative.toAdd x).2)
      left_inv := fun x => by
        rcases x with ⟨u, v⟩
        change Multiplicative.ofAdd (u, α ^ (q - 1) * (α * v)) = Multiplicative.ofAdd (u, v)
        rw [← mul_assoc, hα_inv_mul, one_mul]
      right_inv := fun x => by
        rcases x with ⟨u, v⟩
        change Multiplicative.ofAdd (u, α * (α ^ (q - 1) * v)) = Multiplicative.ofAdd (u, v)
        rw [← mul_assoc, hα_mul_inv, one_mul]
      map_mul' := fun x y => by
        rcases x with ⟨u₁, v₁⟩
        rcases y with ⟨u₂, v₂⟩
        change Multiplicative.ofAdd (u₁ + u₂, α * (v₁ + v₂)) =
          Multiplicative.ofAdd (u₁ + u₂, α * v₁ + α * v₂)
        rw [mul_add] }
  have hψ_pow_apply : ∀ (n : ℕ) (u : ZMod (p ^ r)) (v : R),
      (ψ ^ n) (Multiplicative.ofAdd (u, v)) = Multiplicative.ofAdd (u, α ^ n * v) := by
    intro n
    induction n with
    | zero => intro u v; simp
    | succ t ih =>
      intro u v
      rw [pow_succ', MulAut.mul_apply, ih u v]
      change Multiplicative.ofAdd (u, α * (α ^ t * v)) = Multiplicative.ofAdd (u, α ^ (t + 1) * v)
      rw [← mul_assoc, ← pow_succ']
  have hψ_q : ψ ^ q = 1 := by
    apply MulEquiv.ext
    intro x
    have h1 := hψ_pow_apply q (Multiplicative.toAdd x).1 (Multiplicative.toAdd x).2
    rw [hα_pow, one_mul] at h1
    exact h1
  -- Homomorphism `φ : Q →* MulAut P` sending `ofAdd t ↦ ψ ^ t.val`.
  have hq_dvd_qb : q ∣ q ^ b := dvd_pow_self q (by omega)
  let φ : Q →* MulAut P :=
    { toFun := fun g => ψ ^ (Multiplicative.toAdd g).val
      map_one' := by
        change ψ ^ (0 : ZMod (q ^ b)).val = 1
        simp
      map_mul' := fun g₁ g₂ => by
        change ψ ^ ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val) =
          ψ ^ (Multiplicative.toAdd g₁).val * ψ ^ (Multiplicative.toAdd g₂).val
        rw [← pow_add]
        refine pow_eq_pow_of_modEq hψ_q ?_
        rw [ZMod.val_add]
        exact Nat.mod_modEq _ _ |>.of_dvd hq_dvd_qb }
  let H := P ⋊[φ] Q
  have eHQ : H ≃ P × Q :=
    { toFun := fun x => (x.left, x.right)
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hFinH : Finite H := Finite.of_equiv (P × Q) eHQ.symm
  have hcardH : Nat.card H = p ^ a * q ^ b := by
    rw [Nat.card_congr eHQ, Nat.card_prod, hcardP, hcardQ]
  -- Prove `H` is non-cyclic (in fact non-abelian).
  have hqb_gt1 : 1 < q ^ b := one_lt_pow₀ hq.one_lt (by omega)
  have hone_val : (1 : ZMod (q ^ b)).val = 1 := by
    simpa using ZMod.val_natCast_of_lt hqb_gt1
  have hnot_cyc : ¬ IsCyclic H := by
    intro hcyc
    let g1 : Q := Multiplicative.ofAdd (1 : ZMod (q ^ b))
    let n1 : P := Multiplicative.ofAdd ((0 : ZMod (p ^ r)), (1 : R))
    have hcomm : (SemidirectProduct.inr g1 : H) * (SemidirectProduct.inl n1 : H) =
        (SemidirectProduct.inl n1 : H) * (SemidirectProduct.inr g1 : H) := by
      let _ : CommGroup H := IsCyclic.commGroup
      exact mul_comm _ _
    have hconj : (SemidirectProduct.inl (φ g1 n1) : H) = SemidirectProduct.inl n1 := by
      rw [SemidirectProduct.inl_aut, hcomm, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have hφ_eq : φ g1 n1 = n1 := SemidirectProduct.inl_injective hconj
    have hφ_g1 : φ g1 = ψ := by
      change ψ ^ (1 : ZMod (q ^ b)).val = ψ
      rw [hone_val, pow_one]
    rw [hφ_g1] at hφ_eq
    have h2 := congrArg (fun x : P => (Multiplicative.toAdd x).2) hφ_eq
    change α * (1 : R) = (1 : R) at h2
    rw [mul_one] at h2
    exact hα_ne1 h2
  -- Prove `HasPropertyD H` via the normal Hall subgroup `N = inl.range`.
  have hDH : HasPropertyD H := by
    let N : Subgroup H := (SemidirectProduct.inl : P →* H).range
    have hN_eq_ker : N = SemidirectProduct.rightHom.ker :=
      SemidirectProduct.range_inl_eq_ker_rightHom
    have hNnorm : N.Normal := hN_eq_ker ▸ SemidirectProduct.rightHom.normal_ker
    let eN : P ≃* N :=
      MulEquiv.ofBijective ((SemidirectProduct.inl : P →* H).rangeRestrict)
        ⟨fun x y h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
         fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩⟩
    let eQ : H ⧸ N ≃* Q :=
      (QuotientGroup.quotientMulEquivOfEq hN_eq_ker).trans
        (QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom
          SemidirectProduct.rightHom_surjective)
    have hcardN : Nat.card N = p ^ a := (Nat.card_congr eN.toEquiv).symm.trans hcardP
    have hcardHQ : Nat.card (H ⧸ N) = q ^ b := (Nat.card_congr eQ.toEquiv).trans hcardQ
    have hHall : (Nat.card N).Coprime (Nat.card (H ⧸ N)) := by
      rw [hcardN, hcardHQ]
      exact ((Nat.coprime_primes hp hq).mpr hpq).pow a b
    have : IsCyclic Q := isCyclic_multiplicative_zmod (q ^ b)
    have hDQ : HasPropertyD (H ⧸ N) :=
      hasPropertyD_of_mulEquiv eQ.symm hasPropertyD_of_isCyclic
    refine hasPropertyD_of_normal_hall N hHall hDQ ?_
    -- Classify normal subgroups `L₁, L₂ ≤ N` by pulling back to `ψ`-invariant subgroups of `P`.
    intro L₁ L₂ hL₁ hL₂ hle₁ hle₂ hcardL
    -- Helper: convert `L ≤ N` (normal in `H`) to an `AddSubgroup (ZMod (p^r) × R)` invariant under `α`.
    have hsplit_subgroup : ∀ (L : Subgroup H), L.Normal → L ≤ N →
        ∃ (UA : AddSubgroup (ZMod (p ^ r))) (s : ℕ), s ≤ m ∧
          (∀ (u : ZMod (p ^ r)) (v : R),
            SemidirectProduct.inl (Multiplicative.ofAdd (u, v)) ∈ L ↔
              u ∈ UA ∧ v ∈ Ideal.span {(p : R) ^ s}) ∧
          Nat.card L = Nat.card UA * p ^ ((m - s) * k) := by
      intro L hLnorm hLN
      let U : AddSubgroup (ZMod (p ^ r) × R) :=
        { carrier := {w | SemidirectProduct.inl (Multiplicative.ofAdd w) ∈ L}
          zero_mem' := by change SemidirectProduct.inl 1 ∈ L; rw [map_one]; exact L.one_mem
          add_mem' := fun {w₁ w₂} h₁ h₂ => by
            change SemidirectProduct.inl (Multiplicative.ofAdd w₁ * Multiplicative.ofAdd w₂) ∈ L
            rw [map_mul]
            exact L.mul_mem h₁ h₂
          neg_mem' := fun {w} h => by
            change SemidirectProduct.inl (Multiplicative.ofAdd w)⁻¹ ∈ L
            rw [map_inv]
            exact L.inv_mem h }
      have hU_inv : ∀ w ∈ U, (w.1, α * w.2) ∈ U := by
        rintro ⟨u, v⟩ hw
        let g1 : Q := Multiplicative.ofAdd (1 : ZMod (q ^ b))
        have hconj : SemidirectProduct.inr g1 *
            SemidirectProduct.inl (Multiplicative.ofAdd (u, v)) *
            (SemidirectProduct.inr g1)⁻¹ ∈ L := by
          have := hLnorm.conj_mem _ hw (SemidirectProduct.inr g1)
          simpa [map_inv] using this
        have heq : SemidirectProduct.inr g1 *
            SemidirectProduct.inl (Multiplicative.ofAdd (u, v)) *
            SemidirectProduct.inr g1⁻¹ =
            SemidirectProduct.inl (φ g1 (Multiplicative.ofAdd (u, v))) :=
          (SemidirectProduct.inl_aut g1 _).symm
        rw [← map_inv, heq] at hconj
        have hφ_g1 : φ g1 = ψ := by
          change ψ ^ (1 : ZMod (q ^ b)).val = ψ
          rw [hone_val, pow_one]
        rw [hφ_g1] at hconj
        exact hconj
      have hU_pow : ∀ (t : ℕ) (u : ZMod (p ^ r)) (v : R), (u, v) ∈ U → (u, α ^ t * v) ∈ U := by
        intro t
        induction t with
        | zero => intro u v hw; simpa using hw
        | succ j ih =>
          intro u v hw
          have h1 := hU_inv _ (ih u v hw)
          simpa [pow_succ', mul_assoc] using h1
      -- Idempotent splitting: `(u, v) ∈ U → (u, 0) ∈ U ∧ (0, v) ∈ U`.
      have hcop_q_pa : Nat.Coprime q (p ^ a) :=
        ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right a
      let c : ℕ := ((q : ZMod (p ^ a))⁻¹).val
      have hcq_mod : ((c * q : ℕ) : ZMod (p ^ a)) = 1 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        exact ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime q (p ^ a)).mpr hcop_q_pa)
      have hcq_pr : ((c * q : ℕ) : ZMod (p ^ r)) = 1 := by
        have hdvd : p ^ r ∣ p ^ a := pow_dvd_pow p hr_le_a
        have h := congrArg (ZMod.castHom hdvd (ZMod (p ^ r))) hcq_mod
        rw [map_natCast, map_one] at h
        exact h
      have hU_split : ∀ (u : ZMod (p ^ r)) (v : R), (u, v) ∈ U → (u, (0 : R)) ∈ U := by
        intro u v huv
        have hsum_mem : (∑ t ∈ Finset.range q, (u, α ^ t * v)) ∈ U :=
          U.sum_mem fun t _ => hU_pow t u v huv
        have hsum_eval : (∑ t ∈ Finset.range q, (u, α ^ t * v)) = (q • u, (0 : R)) := by
          apply Prod.ext
          · rw [Prod.fst_sum]
            simp
          · rw [Prod.snd_sum, ← Finset.sum_mul, hα_sum, zero_mul]
        rw [hsum_eval] at hsum_mem
        have hc_mem : c • (q • u, (0 : R)) ∈ U := U.nsmul_mem hsum_mem c
        have hc_eval : c • (q • u, (0 : R)) = (u, (0 : R)) := by
          apply Prod.ext
          · change c • (q • u) = u
            rw [← mul_nsmul', nsmul_eq_mul, hcq_pr, one_mul]
          · simp
        rwa [hc_eval] at hc_mem
      let UA : AddSubgroup (ZMod (p ^ r)) :=
        { carrier := {u | (u, (0 : R)) ∈ U}
          zero_mem' := U.zero_mem
          add_mem' := fun {u₁ u₂} h₁ h₂ => by
            have := U.add_mem h₁ h₂
            simpa using this
          neg_mem' := fun {u} h => by
            have := U.neg_mem h
            simpa using this }
      let UR : AddSubgroup R :=
        { carrier := {v | ((0 : ZMod (p ^ r)), v) ∈ U}
          zero_mem' := U.zero_mem
          add_mem' := fun {v₁ v₂} h₁ h₂ => by
            have := U.add_mem h₁ h₂
            simpa using this
          neg_mem' := fun {v} h => by
            have := U.neg_mem h
            simpa using this }
      have hUR_inv : ∀ v ∈ UR, α * v ∈ UR := fun v hv => hU_inv (0, v) hv
      obtain ⟨I, hI⟩ := galoisRing_addSubgroup_is_ideal D hp UR hUR_inv
      obtain ⟨s, hs_le, hIs⟩ := galoisRing_ideal_eq_span_p_pow D hp I
      refine ⟨UA, s, hs_le, ?_, ?_⟩
      · intro u v
        have hmem_UR : v ∈ UR ↔ v ∈ Ideal.span {(p : R) ^ s} := by
          rw [← hIs, ← hI]
          rfl
        rw [← hmem_UR]
        constructor
        · intro huv
          have hu0 : (u, (0 : R)) ∈ U := hU_split u v huv
          have h0v : ((0 : ZMod (p ^ r)), v) ∈ U := by
            have := U.sub_mem huv hu0
            simpa using this
          exact ⟨hu0, h0v⟩
        · rintro ⟨hu, hv⟩
          have hadd : (u, (0 : R)) + ((0 : ZMod (p ^ r)), v) ∈ U := U.add_mem hu hv
          have hpair : (u, (0 : R)) + ((0 : ZMod (p ^ r)), v) = (u, v) := by
            apply Prod.ext <;> simp
          rw [hpair] at hadd
          exact hadd
      · have hmem_iff : ∀ (u : ZMod (p ^ r)) (v : R),
            SemidirectProduct.inl (Multiplicative.ofAdd (u, v)) ∈ L ↔
              u ∈ UA ∧ v ∈ Ideal.span {(p : R) ^ s} := by
          intro u v
          have hmem_UR : v ∈ UR ↔ v ∈ Ideal.span {(p : R) ^ s} := by
            rw [← hIs, ← hI]; rfl
          rw [← hmem_UR]
          constructor
          · intro huv
            have hu0 : (u, (0 : R)) ∈ U := hU_split u v huv
            have h0v : ((0 : ZMod (p ^ r)), v) ∈ U := by
              have := U.sub_mem huv hu0; simpa using this
            exact ⟨hu0, h0v⟩
          · rintro ⟨hu, hv⟩
            have hadd : (u, (0 : R)) + ((0 : ZMod (p ^ r)), v) ∈ U := U.add_mem hu hv
            have hpair : (u, (0 : R)) + ((0 : ZMod (p ^ r)), v) = (u, v) := by
              apply Prod.ext <;> simp
            rw [hpair] at hadd
            exact hadd
        let eL : (UA × Ideal.span {(p : R) ^ s}) ≃ L :=
          { toFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
              ⟨SemidirectProduct.inl (Multiplicative.ofAdd (u, v)), (hmem_iff u v).mpr ⟨hu, hv⟩⟩
            invFun := fun ⟨x, hxL⟩ => by
              have hxN : x ∈ N := hLN hxL
              have hxr : x.right = 1 := by
                rw [hN_eq_ker] at hxN
                exact hxN
              have hx_eq : SemidirectProduct.inl x.left = x :=
                SemidirectProduct.ext rfl hxr.symm
              have hmem : SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd x.left)) ∈ L := by
                simpa [hx_eq] using hxL
              have hp := (hmem_iff _ _).mp hmem
              exact (⟨(Multiplicative.toAdd x.left).1, hp.1⟩, ⟨(Multiplicative.toAdd x.left).2, hp.2⟩)
            left_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => rfl
            right_inv := fun ⟨x, hxL⟩ => by
              apply Subtype.ext
              have hxN : x ∈ N := hLN hxL
              have hxr : x.right = 1 := by
                rw [hN_eq_ker] at hxN
                exact hxN
              exact SemidirectProduct.ext rfl hxr.symm }
        rw [← Nat.card_congr eL, Nat.card_prod, galoisRing_card_span_p_pow D hp hs_le]
    obtain ⟨UA₁, s₁, hs₁, hmem₁, hcard₁⟩ := hsplit_subgroup L₁ hL₁ hle₁
    obtain ⟨UA₂, s₂, hs₂, hmem₂, hcard₂⟩ := hsplit_subgroup L₂ hL₂ hle₂
    -- Express `Nat.card UAᵢ = p ^ jᵢ` with `jᵢ ≤ r < k`.
    have hcard_UA : ∀ UA : AddSubgroup (ZMod (p ^ r)),
        ∃ j ≤ r, Nat.card UA = p ^ j := by
      intro UA
      have hdvd : Nat.card UA ∣ p ^ r := by
        have h1 : Nat.card UA.toSubgroup ∣ Nat.card (Multiplicative (ZMod (p ^ r))) :=
          Subgroup.card_subgroup_dvd_card UA.toSubgroup
        rw [nat_card_multiplicative_zmod (p ^ r)] at h1
        exact h1
      exact (Nat.dvd_prime_pow hp).mp hdvd
    obtain ⟨j₁, hj₁_le, hj₁⟩ := hcard_UA UA₁
    obtain ⟨j₂, hj₂_le, hj₂⟩ := hcard_UA UA₂
    have hpow_eq : p ^ ((m - s₁) * k + j₁) = p ^ ((m - s₂) * k + j₂) := by
      have h1 : Nat.card L₁ = p ^ ((m - s₁) * k + j₁) := by
        rw [hcard₁, hj₁, mul_comm, ← pow_add]
      have h2 : Nat.card L₂ = p ^ ((m - s₂) * k + j₂) := by
        rw [hcard₂, hj₂, mul_comm, ← pow_add]
      rw [← h1, ← h2, hcardL]
    have hexp_eq : (m - s₁) * k + j₁ = (m - s₂) * k + j₂ :=
      Nat.pow_right_injective hp.two_le hpow_eq
    have hj₁_lt : j₁ < k := lt_of_le_of_lt hj₁_le hr_lt
    have hj₂_lt : j₂ < k := lt_of_le_of_lt hj₂_le hr_lt
    have hdiv_eq : m - s₁ = m - s₂ := by
      have h1 : ((m - s₁) * k + j₁) / k = m - s₁ := by
        rw [mul_comm (m - s₁) k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj₁_lt, add_zero]
      have h2 : ((m - s₂) * k + j₂) / k = m - s₂ := by
        rw [mul_comm (m - s₂) k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj₂_lt, add_zero]
      rw [← h1, ← h2, hexp_eq]
    have hs_eq : s₁ = s₂ := by omega
    have hj_eq : j₁ = j₂ := by
      rw [hdiv_eq] at hexp_eq
      omega
    -- Deduce `UA₁ = UA₂` using cyclicity of `Multiplicative (ZMod (p ^ r))`.
    have hUA_eq : UA₁ = UA₂ := by
      have : IsCyclic (Multiplicative (ZMod (p ^ r))) := isCyclic_multiplicative_zmod (p ^ r)
      let M₁ : Subgroup (Multiplicative (ZMod (p ^ r))) := UA₁.toSubgroup
      let M₂ : Subgroup (Multiplicative (ZMod (p ^ r))) := UA₂.toSubgroup
      have hMcard : Nat.card M₁ = Nat.card M₂ := by
        change Nat.card UA₁ = Nat.card UA₂
        rw [hj₁, hj₂, hj_eq]
      have hMeq : M₁ = M₂ := subgroup_eq_of_card_eq_of_isCyclic hMcard
      ext u
      change Multiplicative.ofAdd u ∈ M₁ ↔ Multiplicative.ofAdd u ∈ M₂
      rw [hMeq]
    -- Finally deduce `L₁ = L₂`.
    ext x
    constructor
    · intro hx₁
      have hxN : x ∈ N := hle₁ hx₁
      have hxr : x.right = 1 := by
        rw [hN_eq_ker] at hxN
        exact hxN
      have hx_eq : SemidirectProduct.inl x.left = x := SemidirectProduct.ext rfl hxr.symm
      rw [← hx_eq] at hx₁ ⊢
      have hm1 := (hmem₁ (Multiplicative.toAdd x.left).1 (Multiplicative.toAdd x.left).2).mp hx₁
      rw [hUA_eq, hs_eq] at hm1
      exact (hmem₂ _ _).mpr hm1
    · intro hx₂
      have hxN : x ∈ N := hle₂ hx₂
      have hxr : x.right = 1 := by
        rw [hN_eq_ker] at hxN
        exact hxN
      have hx_eq : SemidirectProduct.inl x.left = x := SemidirectProduct.ext rfl hxr.symm
      rw [← hx_eq] at hx₂ ⊢
      have hm2 := (hmem₂ (Multiplicative.toAdd x.left).1 (Multiplicative.toAdd x.left).2).mp hx₂
      rw [← hUA_eq, ← hs_eq] at hm2
      exact (hmem₁ _ _).mpr hm2
  exact ⟨H, inferInstance, inferInstance, hcardH, hDH, hnot_cyc⟩

/-- **Sufficiency for Das Problem 7.1**: For every positive integer `n` satisfying
`PazderskiCondition n`, there exists a finite non-cyclic group of order `n` with property `D`. -/
theorem exists_noncyclic_hasPropertyD_of_pazderski {n : ℕ} (hn : n ≠ 0)
    (hPaz : PazderskiCondition n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G := by
  obtain ⟨p, q, k₀, hp, hq, hpq, hpn, hqn, hk₀_ge1, hk₀_le, hqdvd⟩ := hPaz
  have hord_le : orderOf (p : ZMod q) ≤ n.factorization p := by
    have hpow : (p : ZMod q) ^ k₀ = 1 := by
      have hge : 1 ≤ p ^ k₀ := Nat.one_le_pow _ _ hp.pos
      have h0 : ((p ^ k₀ - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqdvd
      rw [Nat.cast_sub hge, Nat.cast_one, Nat.cast_pow, sub_eq_zero] at h0
      exact h0
    have hdvd : orderOf (p : ZMod q) ∣ k₀ := orderOf_dvd_of_pow_eq_one hpow
    exact (Nat.le_of_dvd (by omega) hdvd).trans hk₀_le
  let a := n.factorization p
  let b := n.factorization q
  have hb_ge1 : 1 ≤ b := by
    have hpos : 0 < n.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩ |> fun h => by
          rwa [Nat.support_factorization]))
    exact hpos
  have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
  have hqb_dvd : q ^ b ∣ n := Nat.ordProj_dvd n q
  have hcop_pq : (p ^ a).Coprime (q ^ b) := ((Nat.coprime_primes hp hq).mpr hpq).pow a b
  have hpq_dvd : p ^ a * q ^ b ∣ n := hcop_pq.mul_dvd_of_dvd_of_dvd hpa_dvd hqb_dvd
  let s := n / (p ^ a * q ^ b)
  have hn_eq : p ^ a * q ^ b * s = n := Nat.mul_div_cancel' hpq_dvd
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero] at hn_eq
    exact hn hn_eq.symm
  have hcop_ps : (p ^ a).Coprime s := by
    refine Nat.Coprime.pow_left a ?_
    rw [hp.coprime_iff_not_dvd]
    intro hps
    have hp_succ : p ^ (a + 1) ∣ n := by
      rw [← hn_eq, pow_succ]
      obtain ⟨t, ht⟩ := hps
      refine ⟨q ^ b * t, ?_⟩
      rw [ht]; ring
    have hle := (hp.pow_dvd_iff_le_factorization hn).mp hp_succ
    omega
  have hcop_qs : (q ^ b).Coprime s := by
    refine Nat.Coprime.pow_left b ?_
    rw [hq.coprime_iff_not_dvd]
    intro hqs
    have hq_succ : q ^ (b + 1) ∣ n := by
      rw [← hn_eq, pow_succ]
      obtain ⟨t, ht⟩ := hqs
      refine ⟨p ^ a * t, ?_⟩
      rw [ht]; ring
    have hle := (hq.pow_dvd_iff_le_factorization hn).mp hq_succ
    omega
  have hcop_H_s : (p ^ a * q ^ b).Coprime s := hcop_ps.mul_left hcop_qs
  obtain ⟨H, hGrpH, hFinH, hcardH, hDH, hnot_cycH⟩ :=
    exists_nonabelian_propertyD_prime_power_pair hp hq hpq hb_ge1 hord_le
  have : NeZero s := ⟨hs_ne0⟩
  let Cs := Multiplicative (ZMod s)
  have : IsCyclic Cs := isCyclic_multiplicative_zmod s
  have hcardCs : Nat.card Cs = s := nat_card_multiplicative_zmod s
  refine ⟨H × Cs, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [Nat.card_prod, hcardH, hcardCs, hn_eq]
  · refine hasPropertyD_prod_of_coprime ?_ hDH hasPropertyD_of_isCyclic
    rw [hcardH, hcardCs]
    exact hcop_H_s
  · intro hcyc
    exact hnot_cycH (isCyclic_of_surjective (MonoidHom.fst H Cs) Prod.fst_surjective)

end SemidirectConstruction

end PropertyD
