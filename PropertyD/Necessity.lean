module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Nat.Factorization.Basic
public import PropertyD.Defs
public import PropertyD.Construction

/-!
# Pazderski's Criterion and Full Resolution of Das Problem 7.1

This module gives a self-contained elementary proof of Pazderski's characterization of finite
nilpotent numbers (necessity direction `(2) → (3)`):

  If `G` is a finite group whose order `|G|` fails `PazderskiCondition |G|` (meaning no distinct
  primes `p, q ∣ |G|` and `1 ≤ k ≤ v_p(|G|)` satisfy `q ∣ p^k - 1`), then `G` is nilpotent.

Combining this with Das Lemma 2.1(4) (`Defs.lean`) and the Galois-ring semidirect product engine
(`Construction.lean`), we establish the complete three-way equivalence `problem7_1_tfae`
resolving Das (`arXiv:2611.36043v1`) Problem 7.1 affirmatively for all `n ≥ 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace PropertyD

/-- `¬ PazderskiCondition` passes to every positive divisor `d ∣ n` of a positive `n`. -/
theorem not_pazderski_of_dvd {n d : ℕ} (hn0 : n ≠ 0) (hn : ¬ PazderskiCondition n)
    (hd : d ∣ n) (hd0 : d ≠ 0) : ¬ PazderskiCondition d := by
  intro ⟨p, q, k, hp, hq, hpq, hpd, hqd, hk1, hkle, hqdvd⟩
  have hfac : d.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd hd0 hn0).mpr hd p
  exact hn ⟨p, q, k, hp, hq, hpq, hpd.trans hd, hqd.trans hd, hk1, hkle.trans hfac, hqdvd⟩

/-- Helper: if `ψ ^ q = 1`, then `ψ ^ x = ψ ^ y` whenever `x ≡ y [MOD q]`. -/
private theorem aut_pow_eq_of_modEq {M : Type*} [Monoid M] {ψ : M} {q : ℕ}
    (hψ : ψ ^ q = 1) {x y : ℕ} (h : x ≡ y [MOD q]) : ψ ^ x = ψ ^ y := by
  have hmod : ∀ n : ℕ, ψ ^ n = ψ ^ (n % q) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n q]
    rw [pow_add, pow_mul, hψ, one_pow, one_mul]
  rw [hmod x, hmod y, h]

/-- Fixed-point prime-order automorphism lemma: if a finite `p`-group `P` of order `p^a` admits a
nontrivial automorphism `σ` of prime order `q ≠ p`, then `q ∣ p^k - 1` for some `1 ≤ k ≤ a`. -/
theorem prime_dvd_pow_sub_one_of_aut_pGroup {P : Type*} [Group P] [Finite P]
    {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcardP : Nat.card P = p ^ a)
    (σ : MulAut P) (hσq : σ ^ q = 1) (hσ1 : σ ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ a ∧ q ∣ p ^ k - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let Q := Multiplicative (ZMod q)
  have hQ_card : Nat.card Q = q ^ 1 := by
    rw [nat_card_multiplicative_zmod, pow_one]
  have hQp : IsPGroup q Q := IsPGroup.of_card hQ_card
  let _ : MulAction Q P :=
    { smul := fun g x => (σ ^ (Multiplicative.toAdd g).val) x
      one_smul := fun x => by
        change (σ ^ (0 : ZMod q).val) x = x
        simp
      mul_smul := fun g₁ g₂ x => by
        change (σ ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val) x =
          (σ ^ (Multiplicative.toAdd g₁).val) ((σ ^ (Multiplicative.toAdd g₂).val) x)
        have hpow : σ ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val =
            σ ^ ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) := by
          refine aut_pow_eq_of_modEq hσq ?_
          rw [ZMod.val_add]
          exact Nat.mod_modEq _ _
        rw [hpow, pow_add, MulAut.mul_apply] }
  let P₀ : Subgroup P :=
    { carrier := {x | σ x = x}
      one_mem' := map_one σ
      mul_mem' := fun {x y} hx hy => by
        change σ (x * y) = x * y
        rw [map_mul, hx, hy]
      inv_mem' := fun {x} hx => by
        change σ x⁻¹ = x⁻¹
        rw [map_inv, hx] }
  have hfix_iff : ∀ x : P, x ∈ MulAction.fixedPoints Q P ↔ x ∈ P₀ := by
    intro x
    constructor
    · intro hx
      have h1 := hx (Multiplicative.ofAdd (1 : ZMod q))
      have hv1 : (1 : ZMod q).val = 1 := by
        simpa using ZMod.val_natCast_of_lt hq.one_lt
      change (σ ^ (1 : ZMod q).val) x = x at h1
      rw [hv1, pow_one] at h1
      exact h1
    · intro hx g
      change (σ ^ (Multiplicative.toAdd g).val) x = x
      have hpow_fix : ∀ n : ℕ, (σ ^ n) x = x := by
        intro n
        induction n with
        | zero => simp
        | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; exact hx
      exact hpow_fix _
  have hcard_fix : Nat.card (MulAction.fixedPoints Q P) = Nat.card P₀ :=
    Nat.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x, (hfix_iff x).mp hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (hfix_iff x).mpr hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hdvd : Nat.card P₀ ∣ p ^ a := by
    rw [← hcardP]
    exact Subgroup.card_subgroup_dvd_card P₀
  obtain ⟨c, hc_le, hcardP₀⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hc_lt : c < a := by
    have hP₀_lt : P₀ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hσ1
      ext x
      have : x ∈ P₀ := htop ▸ Subgroup.mem_top x
      exact this
    have hcard_lt : Nat.card P₀ < Nat.card P := by
      let _ : Fintype P₀ := Fintype.ofFinite P₀
      let _ : Fintype P := Fintype.ofFinite P
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hne : P₀ ≠ ⊤ := hP₀_lt.ne
      have hss : (P₀ : Set P) ⊂ Set.univ := by
        refine Set.ssubset_univ_iff.mpr fun huniv => hne ?_
        ext x
        simp [← SetLike.mem_coe, huniv]
      simpa using Set.card_lt_card hss
    rw [hcardP₀, hcardP] at hcard_lt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hcard_lt
  have hmod : Nat.card P ≡ Nat.card (MulAction.fixedPoints Q P) [MOD q] :=
    hQp.card_modEq_card_fixedPoints P
  rw [hcardP, hcard_fix, hcardP₀] at hmod
  have hle_pow : p ^ c ≤ p ^ a := Nat.pow_le_pow_right hp.pos hc_le
  have hqdvd_sub : q ∣ p ^ a - p ^ c := (Nat.modEq_iff_dvd' hle_pow).mp hmod.symm
  have hfact : p ^ a - p ^ c = p ^ c * (p ^ (a - c) - 1) := by
    have ha : a = c + (a - c) := (Nat.add_sub_of_le hc_le).symm
    conv_lhs => rw [ha, pow_add]
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hfact] at hqdvd_sub
  have hcop : q.Coprime (p ^ c) := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right c
  exact ⟨a - c, by omega, by omega, hcop.dvd_of_dvd_mul_left hqdvd_sub⟩

/-- The centralizer of a normal subgroup is normal. -/
theorem normal_centralizer_of_normal {G : Type*} [Group G] (P : Subgroup G) [hP : P.Normal] :
    (Subgroup.centralizer (P : Set G)).Normal := by
  constructor
  intro z hz g
  rw [Subgroup.mem_centralizer_iff] at hz ⊢
  intro x hx
  have hgx : g⁻¹ * x * g ∈ P := by
    have := hP.conj_mem x hx g⁻¹
    simpa using this
  have hcomm := hz (g⁻¹ * x * g) hgx
  calc
    x * (g * z * g⁻¹) = g * ((g⁻¹ * x * g) * z) * g⁻¹ := by simp [mul_assoc]
    _ = g * (z * (g⁻¹ * x * g)) * g⁻¹ := by rw [hcomm]
    _ = (g * z * g⁻¹) * x := by simp [mul_assoc]

/-- Helper: a positive natural number all of whose prime divisors equal `p` is a power of `p`. -/
private theorem eq_prime_pow_of_prime_dvd {n p : ℕ} (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q = p) : ∃ a : ℕ, n = p ^ a := by
  refine ⟨n.factorization p, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  unfold Finsupp.prod
  by_cases hp : p ∈ n.factorization.support
  · rw [Finset.prod_eq_single p]
    · intro q hq hqp
      have hq' : q.Prime ∧ q ∣ n := by
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
        exact ⟨hq.1, hq.2.1⟩
      exact absurd (h q hq'.1 hq'.2) hqp
    · intro hnot; exact absurd hp hnot
  · have hsupp : n.factorization.support = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have hq' : q.Prime ∧ q ∣ n := by
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
        exact ⟨hq.1, hq.2.1⟩
      rw [h q hq'.1 hq'.2] at hq
      exact hp hq
    have hf0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hsupp, Finset.prod_empty, hf0, pow_zero]

/-- Under `¬ PazderskiCondition |G|`, the centralizer quotient `G / C_G(P)` of any normal
`p`-subgroup `P ⊴ G` is a `p`-group. -/
theorem isPGroup_quotient_centralizer_of_not_pazderski {G : Type*} [Group G] [Finite G]
    (hPaz : ¬ PazderskiCondition (Nat.card G)) {p : ℕ} (hp : p.Prime)
    (P : Subgroup G) [hPnorm : P.Normal] (hP : IsPGroup p P) :
    IsPGroup p (G ⧸ Subgroup.centralizer (P : Set G)) := by
  have : Fact p.Prime := ⟨hp⟩
  let C := Subgroup.centralizer (P : Set G)
  have hCnorm : C.Normal := normal_centralizer_of_normal P
  have hcard_ne0 : Nat.card (G ⧸ C) ≠ 0 := Nat.card_pos.ne'
  obtain ⟨e, he⟩ := eq_prime_pow_of_prime_dvd hcard_ne0 (p := p) (by
    intro q hq hqdvd
    by_contra hqp
    have hq_ne : p ≠ q := fun h => hqp h.symm
    have : Fact q.Prime := ⟨hq⟩
    let _ : Fintype (G ⧸ C) := Fintype.ofFinite (G ⧸ C)
    rw [Nat.card_eq_fintype_card] at hqdvd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card q hqdvd
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C x
    have hgq : g ^ q ∈ C := by
      have hpow : (QuotientGroup.mk' C g) ^ q = 1 := by
        rw [← hx]; exact pow_orderOf_eq_one _
      rw [← map_pow] at hpow
      exact (QuotientGroup.eq_one_iff _).mp hpow
    have hg_notC : g ∉ C := by
      intro hgC
      have h1 : QuotientGroup.mk' C g = 1 := (QuotientGroup.eq_one_iff g).mpr hgC
      rw [h1, orderOf_one] at hx
      exact hq.ne_one hx.symm
    let σ : MulAut P :=
      { toFun := fun y => ⟨g * y.1 * g⁻¹, hPnorm.conj_mem y.1 y.2 g⟩
        invFun := fun y => ⟨g⁻¹ * y.1 * g, by
          have := hPnorm.conj_mem y.1 y.2 g⁻¹
          simpa using this⟩
        left_inv := fun y => Subtype.ext (by simp [mul_assoc])
        right_inv := fun y => Subtype.ext (by simp [mul_assoc])
        map_mul' := fun y₁ y₂ => Subtype.ext (by simp [mul_assoc]) }
    have hσ_pow : ∀ (n : ℕ) (y : P), (σ ^ n) y = ⟨g ^ n * y.1 * (g ^ n)⁻¹, by
        have := hPnorm.conj_mem y.1 y.2 (g ^ n)
        exact this⟩ := by
      intro n
      induction n with
      | zero => intro y; apply Subtype.ext; simp
      | succ k ih =>
        intro y
        rw [pow_succ', MulAut.mul_apply, ih y]
        apply Subtype.ext
        change g * (g ^ k * y.1 * (g ^ k)⁻¹) * g⁻¹ = g ^ (k + 1) * y.1 * (g ^ (k + 1))⁻¹
        rw [pow_succ', mul_inv_rev]
        simp [mul_assoc]
    have hσq : σ ^ q = 1 := by
      ext y
      have h1 := hσ_pow q y
      have hcomm := Subgroup.mem_centralizer_iff.mp hgq y.1 y.2
      have hv : ((σ ^ q) y).1 = g ^ q * y.1 * (g ^ q)⁻¹ := congrArg Subtype.val h1
      change ((σ ^ q) y).1 = y.1
      rw [hv, ← hcomm, mul_assoc, mul_inv_cancel, mul_one]
    have hσ1 : σ ≠ 1 := by
      intro h1
      apply hg_notC
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      have hsy := congrArg (fun f : MulAut P => (f ⟨y, hy⟩).1) h1
      change g * y * g⁻¹ = y at hsy
      calc
        y * g = (g * y * g⁻¹) * g := by rw [hsy]
        _ = g * y := by simp [mul_assoc]
    obtain ⟨a, ha⟩ := hP.exists_card_eq
    obtain ⟨k, hk1, hka, hq_dvd_pk⟩ := prime_dvd_pow_sub_one_of_aut_pGroup hp hq hq_ne ha σ hσq hσ1
    have hpa_dvd : p ^ a ∣ Nat.card G := ha ▸ Subgroup.card_subgroup_dvd_card P
    have ha_le : a ≤ (Nat.card G).factorization p :=
      (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hpa_dvd
    have hp_dvd_G : p ∣ Nat.card G :=
      (dvd_pow_self p (by omega : a ≠ 0)).trans hpa_dvd
    have hq_dvd_G : q ∣ Nat.card G := by
      rw [← Nat.card_eq_fintype_card] at hqdvd
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup C
      exact hqdvd.trans ⟨Nat.card C, hlag⟩
    exact hPaz ⟨p, q, k, hp, hq, hq_ne, hp_dvd_G, hq_dvd_G, hk1, hka.trans ha_le, hq_dvd_pk⟩)
  exact IsPGroup.of_card he

/-- Helper: conjugation of a subgroup `H` by `g` as `H.map (MulAut.conj g)`. -/
private def conjSubgroup {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

private theorem mem_conjSubgroup {G : Type*} [Group G] {g x : G} {H : Subgroup G} :
    x ∈ conjSubgroup g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change g⁻¹ * (g * y * g⁻¹) * g ∈ H
    simpa [mul_assoc] using hy
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    change g * (g⁻¹ * x * g) * g⁻¹ = x
    simp [mul_assoc]

private theorem conjSubgroup_isCoatom {G : Type*} [Group G] {g : G} {M : Subgroup G}
    (hM : IsCoatom M) : IsCoatom (conjSubgroup g M) := by
  refine ⟨?_, ?_⟩
  · intro htop
    apply hM.1
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have hgx : g * x * g⁻¹ ∈ conjSubgroup g M := htop ▸ Subgroup.mem_top _
    have := mem_conjSubgroup.mp hgx
    simpa [mul_assoc] using this
  · intro K hlt
    let K' := conjSubgroup g⁻¹ K
    have hMK' : M < K' := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        rw [mem_conjSubgroup, inv_inv]
        exact hlt.le (mem_conjSubgroup.mpr (by simpa [mul_assoc] using hx))
      · intro heq
        apply hlt.ne
        ext x
        have h1 : g⁻¹ * x * g ∈ M ↔ g⁻¹ * x * g ∈ K' := by rw [heq]
        rw [mem_conjSubgroup]
        have h2 : g⁻¹ * x * g ∈ K' ↔ x ∈ K := by
          rw [mem_conjSubgroup, inv_inv]
          simp [mul_assoc]
        exact h1.trans h2
    have hK'top : K' = ⊤ := hM.2 K' hMK'
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have hx' : g⁻¹ * x * g ∈ K' := hK'top ▸ Subgroup.mem_top _
    rw [mem_conjSubgroup, inv_inv] at hx'
    simpa [mul_assoc] using hx'

private theorem subsingleton_of_natCard_le_one {α : Type*} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.card_le_one_iff_subsingleton.mp h

private theorem normal_of_normalizer_eq_top {G : Type*} [Group G] {H : Subgroup G}
    (h : Subgroup.normalizer (H : Set G) = ⊤) : H.Normal :=
  ⟨fun x hx g => by
    have hg : g ∈ Subgroup.normalizer (H : Set G) := h ▸ Subgroup.mem_top g
    exact (Subgroup.mem_normalizer_iff.mp hg x).mp hx⟩

/-- A finite non-nilpotent group with no nontrivial proper normal subgroups cannot have all proper
subgroups nilpotent (classical Schmidt–Iwasawa counting argument). -/
theorem not_isSimple_of_proper_subgroups_nilpotent {G : Type*} [Group G] [Finite G]
    (hnotnilp : ¬ Group.IsNilpotent G)
    (hproper : ∀ H : Subgroup G, H < ⊤ → Group.IsNilpotent H)
    (hsimple : ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤) : False := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hnt : Nontrivial G := by
    by_contra htriv
    rw [not_nontrivial_iff_subsingleton] at htriv
    have : Group.IsNilpotent G :=
      ((Group.isNilpotent_of_finite_tfae (G := G)).out 3 1 rfl rfl).mp
        fun H hH => absurd (Subsingleton.elim H ⊤) hH.1
    exact hnotnilp this
  have hnotcyc : ¬ IsCyclic G := by
    intro hcyc
    let _ : CommGroup G := IsCyclic.commGroup
    have : Group.IsNilpotent G :=
      ((Group.isNilpotent_of_finite_tfae (G := G)).out 3 1 rfl rfl).mp
        fun H _ => Subgroup.normal_of_isMulCommutative H
    exact hnotnilp this
  -- Every maximal proper subgroup `M` is nontrivial, self-normalizing, and of index ≥ 2.
  have hcoatom_props : ∀ M : Subgroup G, IsCoatom M →
      2 ≤ Nat.card M ∧ Subgroup.normalizer (M : Set G) = M ∧ 2 ≤ M.index := by
    intro M hM
    have hMne_bot : M ≠ ⊥ := by
      intro hbot
      have hex : ∃ x : G, x ≠ 1 := exists_ne 1
      obtain ⟨x, hx⟩ := hex
      have hlt : M < Subgroup.zpowers x := by
        rw [hbot]
        refine lt_of_le_of_ne bot_le ?_
        intro heq
        have : x ∈ (⊥ : Subgroup G) := heq ▸ Subgroup.mem_zpowers x
        exact hx (Subgroup.mem_bot.mp this)
      have htop : Subgroup.zpowers x = ⊤ := hM.2 _ hlt
      exact hnotcyc ⟨x, fun g => by
        have : g ∈ Subgroup.zpowers x := htop ▸ Subgroup.mem_top g
        simpa [Subgroup.mem_zpowers_iff] using this⟩
    have hcardM : 2 ≤ Nat.card M := by
      by_contra hlt2
      have hle1 : Nat.card M ≤ 1 := by omega
      have hsub : Subsingleton M := subsingleton_of_natCard_le_one hle1
      apply hMne_bot
      ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : M) 1)
      · rintro rfl; exact M.one_mem
    have hnormM : Subgroup.normalizer (M : Set G) = M := by
      have hle : M ≤ Subgroup.normalizer (M : Set G) := Subgroup.le_normalizer
      by_contra hne
      have hlt : M < Subgroup.normalizer (M : Set G) := lt_of_le_of_ne hle (Ne.symm hne)
      have htop : Subgroup.normalizer (M : Set G) = ⊤ := hM.2 _ hlt
      have hMnorm : M.Normal := normal_of_normalizer_eq_top htop
      rcases hsimple M hMnorm with h1 | h2
      · exact hMne_bot h1
      · exact hM.1 h2
    have hidxM : 2 ≤ M.index := by
      have hne1 : M.index ≠ 1 := fun h1 => hM.1 (Subgroup.index_eq_one.mp h1)
      have hne0 : M.index ≠ 0 := by
        intro h0
        have hlag := Subgroup.index_mul_card M
        rw [h0, zero_mul] at hlag
        exact Nat.card_pos.ne' hlag.symm
      omega
    exact ⟨hcardM, hnormM, hidxM⟩
  -- Step 1: Any two distinct maximal subgroups intersect trivially (`M₁ ⊓ M₂ = ⊥`).
  have hdisj_max : ∀ M₁ M₂ : Subgroup G, IsCoatom M₁ → IsCoatom M₂ → M₁ ≠ M₂ → M₁ ⊓ M₂ = ⊥ := by
    let pairs : Set (Subgroup G × Subgroup G) :=
      {p | IsCoatom p.1 ∧ IsCoatom p.2 ∧ p.1 ≠ p.2}
    let pairsF : Finset (Subgroup G × Subgroup G) := (Set.toFinite pairs).toFinset
    intro M₁ M₂ hM₁ hM₂ hne12
    have hne_pairs : pairsF.Nonempty :=
      ⟨(M₁, M₂), (Set.Finite.mem_toFinset _).mpr ⟨hM₁, hM₂, hne12⟩⟩
    obtain ⟨⟨A, B⟩, hAB_mem, hAB_max⟩ :=
      Finset.exists_max_image pairsF (fun p => Nat.card (p.1 ⊓ p.2 : Subgroup G)) hne_pairs
    have hAB : (A, B) ∈ pairs := (Set.Finite.mem_toFinset (Set.toFinite pairs)).mp hAB_mem
    let D := A ⊓ B
    have hD_bot : D = ⊥ := by
      by_contra hDne
      have hD_lt_top : D < ⊤ := lt_of_le_of_lt inf_le_left (lt_top_iff_ne_top.mpr hAB.1.1)
      have hND_lt_top : Subgroup.normalizer (D : Set G) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have hDnorm : D.Normal := normal_of_normalizer_eq_top htop
        rcases hsimple D hDnorm with h1 | h2
        · exact hDne h1
        · exact hD_lt_top.ne h2
      obtain ⟨C, hND_le_C, hC⟩ := exists_le_isCoatom_of_lt_top hND_lt_top
      have hmatch : ∀ X : Subgroup G, IsCoatom X → D ≤ X → D < X → X = C := by
        intro X hX hDX hDX_lt
        have hnilpX : Group.IsNilpotent X := hproper X (lt_top_iff_ne_top.mpr hX.1)
        have hncX : NormalizerCondition X := Group.normalizerCondition_of_isNilpotent
        have hsub_lt : D.subgroupOf X < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          apply hDX_lt.ne
          refine le_antisymm hDX fun x hx => ?_
          have : ⟨x, hx⟩ ∈ D.subgroupOf X := htop ▸ Subgroup.mem_top _
          exact this
        have hlt_norm := hncX (D.subgroupOf X) hsub_lt
        have hex : ∃ y : X, y ∈ Subgroup.normalizer ((D.subgroupOf X : Subgroup X) : Set X) ∧
            y ∉ D.subgroupOf X := by
          by_contra hall
          push Not at hall
          exact hlt_norm.ne (le_antisymm hlt_norm.le fun y hy => hall y hy)
        obtain ⟨⟨y, hyX⟩, hyNorm, hyNotD⟩ := hex
        have hy_in_ND : y ∈ Subgroup.normalizer (D : Set G) := by
          rw [Subgroup.mem_normalizer_iff]
          intro d
          constructor
          · intro hd
            have hd' : ⟨d, hDX hd⟩ ∈ D.subgroupOf X := hd
            have hconj := (Subgroup.mem_normalizer_iff.mp hyNorm ⟨d, hDX hd⟩).mp hd'
            exact hconj
          · intro hd
            have hy_inv : y⁻¹ * (y * d * y⁻¹) * y = d := by simp [mul_assoc]
            have hyconjX : y * d * y⁻¹ ∈ X := hDX hd
            have hdX : d ∈ X := by
              rw [← hy_inv]
              exact X.mul_mem (X.mul_mem (X.inv_mem hyX) hyconjX) hyX
            exact (Subgroup.mem_normalizer_iff.mp hyNorm ⟨d, hdX⟩).mpr hd
        have hy_in_XC : y ∈ X ⊓ C := ⟨hyX, hND_le_C hy_in_ND⟩
        have hD_lt_XC : D < X ⊓ C := by
          refine lt_of_le_of_ne (le_inf hDX (Subgroup.le_normalizer.trans hND_le_C)) ?_
          intro heq
          exact hyNotD (heq ▸ hy_in_XC)
        have hcard_lt : Nat.card D < Nat.card (X ⊓ C : Subgroup G) := by
          let _ : Fintype D := Fintype.ofFinite D
          let _ : Fintype (X ⊓ C : Subgroup G) := Fintype.ofFinite (X ⊓ C : Subgroup G)
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Set.card_lt_card hD_lt_XC
        by_contra hXC
        have hmemXC : (X, C) ∈ pairsF :=
          (Set.Finite.mem_toFinset _).mpr ⟨hX, hC, hXC⟩
        have hle : Nat.card (X ⊓ C : Subgroup G) ≤ Nat.card D := hAB_max (X, C) hmemXC
        exact not_lt_of_ge hle hcard_lt
      have hDA_lt : D < A := lt_of_le_of_ne inf_le_left fun h =>
        hAB.2.2 (le_antisymm (h ▸ inf_le_right) (by
          by_contra hnot
          have hlt : A < B := lt_of_le_of_ne (h ▸ inf_le_right) hAB.2.2
          exact hAB.2.1.1 (hAB.1.2 B hlt)))
      have hDB_lt : D < B := lt_of_le_of_ne inf_le_right fun h =>
        hAB.2.2.symm (le_antisymm (h ▸ inf_le_left) (by
          by_contra hnot
          have hlt : B < A := lt_of_le_of_ne (h ▸ inf_le_left) hAB.2.2.symm
          exact hAB.1.1 (hAB.2.1.2 A hlt)))
      have hAC : A = C := hmatch A hAB.1 inf_le_left hDA_lt
      have hBC : B = C := hmatch B hAB.2.1 inf_le_right hDB_lt
      exact hAB.2.2 (hAC.trans hBC.symm)
    have hcard_le : Nat.card (M₁ ⊓ M₂ : Subgroup G) ≤ Nat.card D :=
      hAB_max (M₁, M₂) ((Set.Finite.mem_toFinset _).mpr ⟨hM₁, hM₂, hne12⟩)
    have hcardD : Nat.card D = 1 := by
      rw [hD_bot]
      exact Nat.card_unique
    have hle1 : Nat.card (M₁ ⊓ M₂ : Subgroup G) ≤ 1 := hcardD ▸ hcard_le
    have hsub : Subsingleton (M₁ ⊓ M₂ : Subgroup G) := subsingleton_of_natCard_le_one hle1
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : (M₁ ⊓ M₂ : Subgroup G)) 1)
    · rintro rfl; exact (M₁ ⊓ M₂).one_mem
  -- Step 2: Count non-identity elements covered by the conjugacy class of a maximal subgroup `M`.
  let conjSet : Subgroup G → Finset G := fun M =>
    Finset.univ.filter (fun x => x ≠ 1 ∧ ∃ g : G, x ∈ conjSubgroup g M)
  have hcard_conjSet : ∀ M : Subgroup G, IsCoatom M →
      (conjSet M).card = Nat.card G - M.index := by
    intro M hM
    obtain ⟨_, hnormM, _⟩ := hcoatom_props M hM
    let _ : Fintype (G ⧸ M) := Fintype.ofFinite (G ⧸ M)
    let _ : Fintype {m : M // m.1 ≠ 1} := Fintype.ofFinite {m : M // m.1 ≠ 1}
    let f : (G ⧸ M) × {m : M // m.1 ≠ 1} → G := fun ⟨q, m⟩ =>
      q.out * m.1.1 * q.out⁻¹
    have hf_inj : Function.Injective f := by
      rintro ⟨q₁, m₁⟩ ⟨q₂, m₂⟩ heq
      dsimp [f] at heq
      have hne1 : q₁.out * m₁.1.1 * q₁.out⁻¹ ≠ 1 := by
        intro h1
        apply m₁.2
        calc
          m₁.1.1 = q₁.out⁻¹ * (q₁.out * m₁.1.1 * q₁.out⁻¹) * q₁.out := by simp [mul_assoc]
          _ = q₁.out⁻¹ * 1 * q₁.out := by rw [h1]
          _ = 1 := by simp
      have hm1_in : q₁.out * m₁.1.1 * q₁.out⁻¹ ∈ conjSubgroup q₁.out M :=
        mem_conjSubgroup.mpr (by simp [mul_assoc, m₁.1.2])
      have hm2_in : q₁.out * m₁.1.1 * q₁.out⁻¹ ∈ conjSubgroup q₂.out M := by
        rw [heq]
        exact mem_conjSubgroup.mpr (by simp [mul_assoc, m₂.1.2])
      have hconj_eq : conjSubgroup q₁.out M = conjSubgroup q₂.out M := by
        by_contra hne
        have hbot := hdisj_max _ _ (conjSubgroup_isCoatom hM) (conjSubgroup_isCoatom hM) hne
        have hmem : q₁.out * m₁.1.1 * q₁.out⁻¹ ∈ (⊥ : Subgroup G) := hbot ▸ ⟨hm1_in, hm2_in⟩
        exact hne1 (Subgroup.mem_bot.mp hmem)
      have hq_eq : q₁ = q₂ := by
        have hnorm : q₂.out⁻¹ * q₁.out ∈ Subgroup.normalizer (M : Set G) := by
          rw [Subgroup.mem_normalizer_iff]
          intro m
          have hiff : q₁.out * m * q₁.out⁻¹ ∈ conjSubgroup q₁.out M ↔
              q₁.out * m * q₁.out⁻¹ ∈ conjSubgroup q₂.out M := by rw [hconj_eq]
          rw [mem_conjSubgroup, mem_conjSubgroup] at hiff
          have hL : q₁.out⁻¹ * (q₁.out * m * q₁.out⁻¹) * q₁.out = m := by simp [mul_assoc]
          have hR : q₂.out⁻¹ * (q₁.out * m * q₁.out⁻¹) * q₂.out =
              (q₂.out⁻¹ * q₁.out) * m * (q₂.out⁻¹ * q₁.out)⁻¹ := by
            simp [mul_assoc]
          rw [hL, hR] at hiff
          exact hiff
        rw [hnormM] at hnorm
        have hrel : (QuotientGroup.mk q₁.out : G ⧸ M) = QuotientGroup.mk q₂.out := by
          rw [QuotientGroup.eq]
          have : (q₁.out⁻¹ * q₂.out)⁻¹ = q₂.out⁻¹ * q₁.out := by simp
          rw [← Subgroup.inv_mem_iff, this]
          exact hnorm
        simpa [QuotientGroup.out_eq'] using hrel
      subst hq_eq
      have hm_eq : m₁.1.1 = m₂.1.1 := by
        have h1 := congrArg (fun z => q₁.out⁻¹ * z * q₁.out) heq
        simpa [mul_assoc] using h1
      exact Prod.ext rfl (Subtype.ext (Subtype.ext hm_eq))
    have hf_range : Finset.univ.image f = conjSet M := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, conjSet, Finset.mem_filter]
      constructor
      · rintro ⟨⟨q, m⟩, rfl⟩
        refine ⟨?_, q.out, mem_conjSubgroup.mpr (by dsimp [f]; simp [mul_assoc, m.1.2])⟩
        intro h1
        dsimp [f] at h1
        apply m.2
        calc
          m.1.1 = q.out⁻¹ * (q.out * m.1.1 * q.out⁻¹) * q.out := by simp [mul_assoc]
          _ = q.out⁻¹ * 1 * q.out := by rw [h1]
          _ = 1 := by simp
      · rintro ⟨hx1, g, hgM⟩
        let q : G ⧸ M := QuotientGroup.mk g
        have hrel : g⁻¹ * q.out ∈ M := by
          have : (QuotientGroup.mk q.out : G ⧸ M) = QuotientGroup.mk g := QuotientGroup.out_eq' q
          exact QuotientGroup.eq.mp this.symm
        let h := g⁻¹ * q.out
        have hqout : q.out = g * h := by simp [h]
        have hmM : q.out⁻¹ * x * q.out ∈ M := by
          rw [hqout, mul_inv_rev]
          have h1 : g⁻¹ * x * g ∈ M := mem_conjSubgroup.mp hgM
          have : h⁻¹ * g⁻¹ * x * (g * h) = h⁻¹ * (g⁻¹ * x * g) * h := by simp [mul_assoc]
          rw [this]
          exact M.mul_mem (M.mul_mem (M.inv_mem hrel) h1) hrel
        have hm1 : q.out⁻¹ * x * q.out ≠ 1 := by
          intro h1
          apply hx1
          calc
            x = q.out * (q.out⁻¹ * x * q.out) * q.out⁻¹ := by simp [mul_assoc]
            _ = q.out * 1 * q.out⁻¹ := by rw [h1]
            _ = 1 := by simp
        refine ⟨⟨q, ⟨⟨q.out⁻¹ * x * q.out, hmM⟩, hm1⟩⟩, ?_⟩
        dsimp [f]
        simp [mul_assoc]
    have hcard_im : (conjSet M).card = Fintype.card ((G ⧸ M) × {m : M // m.1 ≠ 1}) := by
      rw [← hf_range, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    have hcard_sub : Fintype.card {m : M // m.1 ≠ 1} = Nat.card M - 1 := by
      let _ : Fintype M := Fintype.ofFinite M
      have heq : Fintype.card {m : M // m.1 ≠ 1} = Fintype.card {m : M // m ≠ (1 : M)} :=
        Fintype.card_congr
          { toFun := fun ⟨m, hm⟩ => ⟨m, fun h => hm (congrArg Subtype.val h)⟩
            invFun := fun ⟨m, hm⟩ => ⟨m, fun h => hm (Subtype.ext h)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq (1 : M), Nat.card_eq_fintype_card]
    have hcard_quot : Fintype.card (G ⧸ M) = M.index := by
      rw [← Nat.card_eq_fintype_card]
      rfl
    rw [hcard_im, Fintype.card_prod, hcard_quot, hcard_sub, Nat.mul_sub_left_distrib, mul_one,
      Subgroup.index_mul_card]
  -- Step 3: Find two non-conjugate maximal subgroups `M` and `M'` and derive counting contradiction.
  obtain ⟨M, _, hM⟩ := exists_le_isCoatom_of_lt_top (bot_lt_top (α := Subgroup G))
  obtain ⟨hcardM, _, hidxM⟩ := hcoatom_props M hM
  have hsub_erase : ∀ K : Subgroup G, conjSet K ⊆ Finset.univ.erase (1 : G) := by
    intro K x hx
    rw [Finset.mem_erase]
    rw [Finset.mem_filter] at hx
    exact ⟨hx.2.1, Finset.mem_univ x⟩
  have hlt_erase : (conjSet M).card < (Finset.univ.erase (1 : G)).card := by
    rw [hcard_conjSet M hM, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    have hGpos : M.index ≤ Nat.card G := by
      have := Subgroup.index_mul_card M
      nlinarith
    omega
  obtain ⟨x, hx_erase, hx_notM⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_erase
  have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx_erase).1
  have hzlt : Subgroup.zpowers x < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    exact hnotcyc ⟨x, fun g => by
      have : g ∈ Subgroup.zpowers x := htop ▸ Subgroup.mem_top g
      simpa [Subgroup.mem_zpowers_iff] using this⟩
  obtain ⟨M', hxM', hM'⟩ := exists_le_isCoatom_of_lt_top hzlt
  obtain ⟨hcardM', _, hidxM'⟩ := hcoatom_props M' hM'
  have hnot_conj : ∀ g : G, M' ≠ conjSubgroup g M := by
    intro g heq
    apply hx_notM
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hx1, g, ?_⟩
    rw [← heq]
    exact hxM' (Subgroup.mem_zpowers x)
  have hdisj_sets : Disjoint (conjSet M) (conjSet M') := by
    rw [Finset.disjoint_left]
    intro y hyM hyM'
    rw [Finset.mem_filter] at hyM hyM'
    obtain ⟨_, hy1, g₁, hg₁⟩ := hyM
    obtain ⟨_, _, g₂, hg₂⟩ := hyM'
    have hne : conjSubgroup g₁ M ≠ conjSubgroup g₂ M' := by
      intro heq
      apply hnot_conj (g₂⁻¹ * g₁)
      ext z
      have hz := congrArg (fun K : Subgroup G => g₂ * z * g₂⁻¹ ∈ K) heq
      have hL : g₂ * z * g₂⁻¹ ∈ conjSubgroup g₁ M ↔ z ∈ conjSubgroup (g₂⁻¹ * g₁) M := by
        rw [mem_conjSubgroup, mem_conjSubgroup]
        simp [mul_assoc]
      have hR : g₂ * z * g₂⁻¹ ∈ conjSubgroup g₂ M' ↔ z ∈ M' := by
        rw [mem_conjSubgroup]
        simp [mul_assoc]
      exact (hR.symm.trans (hz.symm.to_iff.trans hL))
    have hbot := hdisj_max _ _ (conjSubgroup_isCoatom hM) (conjSubgroup_isCoatom hM') hne
    have : y ∈ (⊥ : Subgroup G) := hbot ▸ ⟨hg₁, hg₂⟩
    exact hy1 (Subgroup.mem_bot.mp this)
  have hunion_le : (conjSet M ∪ conjSet M').card ≤ (Finset.univ.erase (1 : G)).card :=
    Finset.card_le_card (Finset.union_subset (hsub_erase M) (hsub_erase M'))
  rw [Finset.card_union_of_disjoint hdisj_sets, hcard_conjSet M hM, hcard_conjSet M' hM',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hunion_le
  have hmul1 : M.index * Nat.card M = Nat.card G := Subgroup.index_mul_card M
  have hmul2 : M'.index * Nat.card M' = Nat.card G := Subgroup.index_mul_card M'
  have h2i1 : 2 * M.index ≤ Nat.card G := by nlinarith
  have h2i2 : 2 * M'.index ≤ Nat.card G := by nlinarith
  omega

/-- **Pazderski's Criterion (Necessity `(2) → (3)`):**
Every finite group `G` whose order `|G|` fails `PazderskiCondition |G|` is nilpotent. -/
theorem isNilpotent_of_not_pazderski {G : Type*} [Group G] [Finite G]
    (hPaz : ¬ PazderskiCondition (Nat.card G)) : Group.IsNilpotent G := by
  -- Strong induction on `n = Nat.card G`.
  suffices h : ∀ n : ℕ, ∀ (H : Type _) [Group H] [Finite H],
      Nat.card H = n → ¬ PazderskiCondition n → Group.IsNilpotent H by
    exact h (Nat.card G) G rfl hPaz
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H _ _ hcardH hPazH
    by_contra hnotnilp
    have hn_ne0 : n ≠ 0 := hcardH ▸ Nat.card_pos.ne'
    have hproper : ∀ K : Subgroup H, K < ⊤ → Group.IsNilpotent K := by
      intro K hKlt
      have hcard_lt : Nat.card K < n := by
        let _ : Fintype K := Fintype.ofFinite K
        let _ : Fintype H := Fintype.ofFinite H
        rw [← hcardH, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hss : (K : Set H) ⊂ Set.univ := by
          refine Set.ssubset_univ_iff.mpr fun huniv => hKlt.ne ?_
          ext x; simp [← SetLike.mem_coe, huniv]
        simpa using Set.card_lt_card hss
      have hdvd : Nat.card K ∣ n := hcardH ▸ Subgroup.card_subgroup_dvd_card K
      exact ih (Nat.card K) hcard_lt K rfl
        (not_pazderski_of_dvd hn_ne0 hPazH hdvd Nat.card_pos.ne')
    have hquot : ∀ N : Subgroup H, [N.Normal] → N ≠ ⊥ → Group.IsNilpotent (H ⧸ N) := by
      intro N _ hNne
      have hcardN_gt1 : 1 < Nat.card N := by
        by_contra hle
        have hsub : Subsingleton N := subsingleton_of_natCard_le_one (by omega)
        apply hNne
        ext x
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx; exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1)
        · rintro rfl; exact N.one_mem
      have hlag : Nat.card (H ⧸ N) * Nat.card N = n := by
        rw [← hcardH]
        exact (Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm
      have hcard_lt : Nat.card (H ⧸ N) < n := by
        have hqpos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        nlinarith
      have hdvd : Nat.card (H ⧸ N) ∣ n := ⟨Nat.card N, hlag.symm⟩
      exact ih (Nat.card (H ⧸ N)) hcard_lt (H ⧸ N) rfl
        (not_pazderski_of_dvd hn_ne0 hPazH hdvd Nat.card_pos.ne')
    -- If `H` has no nontrivial proper normal subgroup, apply the simple-group impossibility lemma.
    by_cases hsimple : ∀ N : Subgroup H, N.Normal → N = ⊥ ∨ N = ⊤
    · exact not_isSimple_of_proper_subgroups_nilpotent hnotnilp hproper hsimple
    · push Not at hsimple
      obtain ⟨N, hNnorm, hNne_bot, hNne_top⟩ := hsimple
      have hnilpN : Group.IsNilpotent N := hproper N (lt_top_iff_ne_top.mpr hNne_top)
      -- Pick a prime `p ∣ Nat.card N` and the unique Sylow `p`-subgroup `P₀` of `N`.
      have hcardN_ne1 : Nat.card N ≠ 1 := by
        intro h1
        have hsub : Subsingleton N := subsingleton_of_natCard_le_one (le_of_eq h1)
        apply hNne_bot
        ext x
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx; exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1)
        · rintro rfl; exact N.one_mem
      obtain ⟨p, hp, hpdvdN⟩ := Nat.exists_prime_and_dvd hcardN_ne1
      have : Fact p.Prime := ⟨hp⟩
      let P₀ : Sylow p N := Classical.arbitrary (Sylow p N)
      let P₀' : Subgroup H := (P₀ : Subgroup N).map N.subtype
      -- `P₀'` is a nontrivial normal `p`-subgroup of `H`.
      have hP₀_card : Nat.card P₀' = Nat.card P₀ :=
        Nat.card_congr
          (Subgroup.equivMapOfInjective (P₀ : Subgroup N) N.subtype Subtype.val_injective).toEquiv.symm
      have hP₀'_p : IsPGroup p P₀' := by
        obtain ⟨k, hk⟩ := P₀.isPGroup'.exists_card_eq
        exact IsPGroup.of_card (hP₀_card.trans hk)
      have hP₀'_ne_bot : P₀' ≠ ⊥ := by
        intro hbot
        have h1 : Nat.card P₀ = 1 := by
          rw [← hP₀_card, hbot]; exact Nat.card_unique
        have hpow : p ^ (Nat.card N).factorization p = 1 := by
          rw [← P₀.card_eq_multiplicity, h1]
        have hfac : 0 < (Nat.card N).factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by rw [Nat.support_factorization, Nat.mem_primeFactors]; exact ⟨hp, hpdvdN, Nat.card_pos.ne'⟩))
        have hgt : 1 < p ^ (Nat.card N).factorization p := one_lt_pow₀ hp.one_lt hfac.ne'
        omega
      have hP₀'_norm : P₀'.Normal := by
        constructor
        intro x hx g
        obtain ⟨⟨y, hyN⟩, hyP₀, rfl⟩ := hx
        let φg : N ≃* N :=
          { toFun := fun z => ⟨g * z.1 * g⁻¹, hNnorm.conj_mem z.1 z.2 g⟩
            invFun := fun z => ⟨g⁻¹ * z.1 * g, by
              have := hNnorm.conj_mem z.1 z.2 g⁻¹
              simpa using this⟩
            left_inv := fun z => Subtype.ext (by simp [mul_assoc])
            right_inv := fun z => Subtype.ext (by simp [mul_assoc])
            map_mul' := fun z₁ z₂ => Subtype.ext (by simp [mul_assoc]) }
        let Q : Subgroup N := (P₀ : Subgroup N).map φg.toMonoidHom
        have hQcard : Nat.card Q = Nat.card P₀ :=
          Nat.card_congr
            (Subgroup.equivMapOfInjective (P₀ : Subgroup N) φg.toMonoidHom φg.injective).toEquiv.symm
        have hQp : IsPGroup p Q := by
          obtain ⟨k, hk⟩ := P₀.isPGroup'.exists_card_eq
          exact IsPGroup.of_card (hQcard.trans hk)
        obtain ⟨Q_syl, hQle⟩ := hQp.exists_le_sylow
        have hQeq_P₀ : Q_syl = P₀ := by
          obtain ⟨u, hu⟩ := MulAction.exists_smul_eq N Q_syl P₀
          rw [← hu]
          exact (Sylow.smul_eq_of_normal (P := Q_syl)).symm
        rw [hQeq_P₀] at hQle
        have hmemQ : φg ⟨y, hyN⟩ ∈ Q := Subgroup.mem_map_of_mem _ hyP₀
        exact ⟨φg ⟨y, hyN⟩, hQle hmemQ, rfl⟩
      -- Apply centralizer-quotient lemma to `P₀' ⊴ H`.
      let K := Subgroup.centralizer (P₀' : Set H)
      have hKnorm : K.Normal := normal_centralizer_of_normal P₀'
      have hHK_p : IsPGroup p (H ⧸ K) :=
        isPGroup_quotient_centralizer_of_not_pazderski (hcardH.symm ▸ hPazH) hp P₀' hP₀'_p
      by_cases hKtop : K = ⊤
      · -- `P₀' ≤ center H`, so `center H ≠ ⊥`, so `H / center H` is nilpotent, hence `H` is nilpotent.
        have hZne : Subgroup.center H ≠ ⊥ := by
          intro hZbot
          apply hP₀'_ne_bot
          rw [eq_bot_iff]
          intro x hx
          have hxZ : x ∈ Subgroup.center H := by
            rw [Subgroup.mem_center_iff]
            intro g
            have hgK : g ∈ K := hKtop ▸ Subgroup.mem_top g
            exact (Subgroup.mem_centralizer_iff.mp hgK x hx).symm
          rw [hZbot] at hxZ
          exact hxZ
        have hnilpQ : Group.IsNilpotent (H ⧸ Subgroup.center H) := hquot (Subgroup.center H) hZne
        exact hnotnilp (Group.of_quotient_center_nilpotent hnilpQ)
      · -- `K < ⊤`, so `K` is nilpotent, and every Sylow subgroup of `H` is normal in `H`.
        have hnilpK : Group.IsNilpotent K := hproper K (lt_top_iff_ne_top.mpr hKtop)
        -- Step A: For every prime `q ≠ p`, every Sylow `q`-subgroup `Q` of `H` lies in `K` and is normal.
        have hQ_normal : ∀ (q : ℕ) [Fact q.Prime], q ≠ p → ∀ Q : Sylow q H, (Q : Subgroup H).Normal := by
          intro q hqFact hqp Q
          have hq : q.Prime := hqFact.out
          -- Every `x ∈ Q` maps to `1` in the `p`-group `H ⧸ K`.
          have hQleK : ∀ R : Sylow q H, (R : Subgroup H) ≤ K := by
            intro R x hx
            obtain ⟨kp, hkp⟩ := hHK_p.exists_card_eq
            obtain ⟨kq, hkq⟩ := R.isPGroup'.exists_card_eq
            have hdvd_p : orderOf (QuotientGroup.mk' K x) ∣ p ^ kp := by
              rw [← hkp]; exact orderOf_dvd_natCard _
            have hdvd_q : orderOf (QuotientGroup.mk' K x) ∣ q ^ kq := by
              have h1 : orderOf (QuotientGroup.mk' K x) ∣ orderOf x := orderOf_map_dvd _ x
              have h2 : orderOf x ∣ Nat.card R := by
                have h3 : orderOf x = orderOf (⟨x, hx⟩ : R) :=
                  orderOf_injective (R : Subgroup H).subtype Subtype.val_injective ⟨x, hx⟩
                rw [h3]; exact orderOf_dvd_natCard _
              rw [hkq] at h2
              exact h1.trans h2
            have hcop : (p ^ kp).Coprime (q ^ kq) :=
              ((Nat.coprime_primes hp hq).mpr hqp.symm).pow kp kq
            have hord1 : orderOf (QuotientGroup.mk' K x) = 1 :=
              Nat.eq_one_of_dvd_coprimes hcop hdvd_p hdvd_q
            exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hord1)
          -- Hence all Sylow `q`-subgroups of `H` are equal (unique Sylow `q`-subgroup of `K`).
          have hQuniq : ∀ R : Sylow q H, R = Q := by
            intro R
            have hsub_p : ∀ S : Sylow q H, IsPGroup q ((S : Subgroup H).subgroupOf K) := by
              intro S
              have hcard_sub : Nat.card ((S : Subgroup H).subgroupOf K) = Nat.card S :=
                Nat.card_congr
                  { toFun := fun x => ⟨x.1.1, x.2⟩
                    invFun := fun y => ⟨⟨y.1, hQleK S y.2⟩, y.2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
              exact IsPGroup.of_card (hcard_sub.trans hk)
            obtain ⟨SK_R, hRle⟩ := (hsub_p R).exists_le_sylow
            obtain ⟨SK_Q, hQle⟩ := (hsub_p Q).exists_le_sylow
            have hSK_eq : SK_R = SK_Q := by
              obtain ⟨u, rfl⟩ := MulAction.exists_smul_eq K SK_R SK_Q
              exact (Sylow.smul_eq_of_normal (P := SK_R)).symm
            -- Note `Nat.card SK_Q ≤ Nat.card Q` because `SK_Q` embeds in `H` as a `q`-subgroup.
            have hQ_max : Nat.card SK_Q ≤ Nat.card Q := by
              let Q' : Subgroup H := (SK_Q : Subgroup K).map K.subtype
              have hQ'card : Nat.card Q' = Nat.card SK_Q :=
                Nat.card_congr
                  (Subgroup.equivMapOfInjective (SK_Q : Subgroup K) K.subtype Subtype.val_injective).toEquiv.symm
              have hQ'p : IsPGroup q Q' := by
                obtain ⟨k, hk⟩ := SK_Q.isPGroup'.exists_card_eq
                exact IsPGroup.of_card (hQ'card.trans hk)
              obtain ⟨S', hQ'le⟩ := hQ'p.exists_le_sylow
              have h1 : Nat.card Q' ≤ Nat.card S' :=
                Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hQ'le)
              have h2 : Nat.card S' = Nat.card Q := by
                rw [S'.card_eq_multiplicity, Q.card_eq_multiplicity]
              omega
            have hcard_eq_sub : ∀ S : Sylow q H,
                Nat.card ((S : Subgroup H).subgroupOf K) = Nat.card S := fun S =>
              Nat.card_congr
                { toFun := fun x => ⟨x.1.1, x.2⟩
                  invFun := fun y => ⟨⟨y.1, hQleK S y.2⟩, y.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            have hR_eq_SK : (R : Subgroup H).subgroupOf K = (SK_Q : Subgroup K) := by
              rw [← hSK_eq]
              have hle_sub : (R : Subgroup H).subgroupOf K ≤ (SK_R : Subgroup K) := hRle
              have hcard_ge : Nat.card (SK_R : Subgroup K) ≤ Nat.card ((R : Subgroup H).subgroupOf K) := by
                rw [hSK_eq, hcard_eq_sub R, R.card_eq_multiplicity, ← Q.card_eq_multiplicity]
                exact hQ_max
              exact Subgroup.eq_of_le_of_card_ge hle_sub hcard_ge
            have hQ_eq_SK : (Q : Subgroup H).subgroupOf K = (SK_Q : Subgroup K) := by
              have hcard_ge : Nat.card (SK_Q : Subgroup K) ≤ Nat.card ((Q : Subgroup H).subgroupOf K) := by
                rw [hcard_eq_sub Q]
                exact hQ_max
              exact Subgroup.eq_of_le_of_card_ge hQle hcard_ge
            ext x
            constructor
            · intro hxR
              have : ⟨x, hQleK R hxR⟩ ∈ (Q : Subgroup H).subgroupOf K :=
                (hR_eq_SK.trans hQ_eq_SK.symm) ▸ hxR
              exact this
            · intro hxQ
              have : ⟨x, hQleK Q hxQ⟩ ∈ (R : Subgroup H).subgroupOf K :=
                (hQ_eq_SK.trans hR_eq_SK.symm) ▸ hxQ
              exact this
          -- Unique Sylow `q`-subgroup is normal.
          constructor
          intro x hx g
          have hconj_eq : g • Q = Q := hQuniq (g • Q)
          have hmem : g * x * g⁻¹ ∈ (g • Q : Sylow q H) := by
            change g * x * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom (Q : Subgroup H)
            exact ⟨x, hx, rfl⟩
          rwa [hconj_eq] at hmem
        -- Step B: Every Sylow `p`-subgroup `P` of `H` is also normal (its normalizer has full order).
        have hP_normal : ∀ P : Sylow p H, (P : Subgroup H).Normal := by
          intro P
          apply normal_of_normalizer_eq_top
          apply Subgroup.eq_top_of_card_eq
          apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
          rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
          intro r
          by_cases hr : r.Prime
          · by_cases hrp : r = p
            · subst hrp
              have hdvd : Nat.card P ∣ Nat.card (Subgroup.normalizer ((P : Subgroup H) : Set H)) :=
                Subgroup.card_dvd_of_le Subgroup.le_normalizer
              rw [P.card_eq_multiplicity] at hdvd
              exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
            · have : Fact r.Prime := ⟨hr⟩
              let Q : Sylow r H := Classical.arbitrary (Sylow r H)
              have hQnorm : (Q : Subgroup H).Normal := hQ_normal r hrp Q
              have hHQ_r : IsPGroup r (H ⧸ Subgroup.centralizer ((Q : Subgroup H) : Set H)) :=
                isPGroup_quotient_centralizer_of_not_pazderski (hcardH.symm ▸ hPazH) hr
                  (Q : Subgroup H) Q.isPGroup'
              have hP_le_CQ : (P : Subgroup H) ≤ Subgroup.centralizer ((Q : Subgroup H) : Set H) := by
                intro x hx
                obtain ⟨kr, hkr⟩ := hHQ_r.exists_card_eq
                obtain ⟨kp, hkp⟩ := P.isPGroup'.exists_card_eq
                let CQ := Subgroup.centralizer ((Q : Subgroup H) : Set H)
                have hCQnorm : CQ.Normal := normal_centralizer_of_normal (Q : Subgroup H)
                have hdvd_r : orderOf (QuotientGroup.mk' CQ x) ∣ r ^ kr := by
                  rw [← hkr]; exact orderOf_dvd_natCard _
                have hdvd_p : orderOf (QuotientGroup.mk' CQ x) ∣ p ^ kp := by
                  have h1 : orderOf (QuotientGroup.mk' CQ x) ∣ orderOf x := orderOf_map_dvd _ x
                  have h2 : orderOf x ∣ Nat.card P := by
                    have h3 : orderOf x = orderOf (⟨x, hx⟩ : P) :=
                      orderOf_injective (P : Subgroup H).subtype Subtype.val_injective ⟨x, hx⟩
                    rw [h3]; exact orderOf_dvd_natCard _
                  rw [hkp] at h2
                  exact h1.trans h2
                have hcop : (r ^ kr).Coprime (p ^ kp) :=
                  ((Nat.coprime_primes hr hp).mpr hrp).pow kr kp
                have hord1 : orderOf (QuotientGroup.mk' CQ x) = 1 :=
                  Nat.eq_one_of_dvd_coprimes hcop hdvd_r hdvd_p
                exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hord1)
              have hQ_le_NP : (Q : Subgroup H) ≤ Subgroup.normalizer ((P : Subgroup H) : Set H) := by
                intro y hy
                rw [Subgroup.mem_normalizer_iff]
                intro x
                constructor
                · intro hxP
                  have hcomm := Subgroup.mem_centralizer_iff.mp (hP_le_CQ hxP) y hy
                  have : y * x * y⁻¹ = x := by
                    rw [hcomm, mul_inv_cancel_right]
                  rwa [this]
                · intro hconj
                  have hcomm := Subgroup.mem_centralizer_iff.mp (hP_le_CQ hconj) y hy
                  have : y * x * y⁻¹ = x := by
                    have h2 : (y * x * y⁻¹) * y = y * (y * x * y⁻¹) := hcomm.symm
                    have h3 : y * x = y * (y * x * y⁻¹) := by simpa [mul_assoc] using h2
                    exact (mul_left_cancel h3).symm
                  rwa [← this]
              have hdvd : Nat.card Q ∣ Nat.card (Subgroup.normalizer ((P : Subgroup H) : Set H)) :=
                Subgroup.card_dvd_of_le hQ_le_NP
              rw [Q.card_eq_multiplicity] at hdvd
              exact (hr.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
          · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
        -- All Sylow subgroups of `H` are normal, hence `H` is nilpotent.
        have hall_norm : ∀ (r : ℕ) (_hr : Fact r.Prime) (S : Sylow r H), (S : Subgroup H).Normal := by
          intro r hr S
          by_cases hrp : r = p
          · subst hrp; exact hP_normal S
          · exact hQ_normal r hrp S
        exact hnotnilp (((Group.isNilpotent_of_finite_tfae (G := H)).out 4 1 rfl rfl).mp hall_norm)

/-- **Full Resolution of Das (`arXiv:2611.36043v1`) Problem 7.1**:
For every positive integer `n`, the following three statements are equivalent:
1. There exists a finite non-cyclic group of order `n` with property `D`.
2. There exists a finite non-nilpotent group of order `n`.
3. `PazderskiCondition n` holds: there exist distinct primes `p, q ∣ n` and `1 ≤ k ≤ v_p(n)`
   such that `q ∣ p^k - 1`. -/
theorem problem7_1_tfae {n : ℕ} (hn : n ≠ 0) :
    List.TFAE
      [∃ (G : Type) (_ : Group G) (_ : Finite G),
          Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G,
       ∃ (G : Type) (_ : Group G) (_ : Finite G),
          Nat.card G = n ∧ ¬ Group.IsNilpotent G,
       PazderskiCondition n] := by
  tfae_have 1 → 2 := by
    rintro ⟨G, _, _, hcard, hD, hnotcyc⟩
    refine ⟨G, ‹_›, ‹_›, hcard, fun hnilp => ?_⟩
    exact hnotcyc (isCyclic_of_isNilpotent_hasPropertyD hD)
  tfae_have 2 → 3 := by
    rintro ⟨G, _, _, hcard, hnotnilp⟩
    by_contra hnotPaz
    exact hnotnilp (isNilpotent_of_not_pazderski (hcard.symm ▸ hnotPaz))
  tfae_have 3 → 1 := exists_noncyclic_hasPropertyD_of_pazderski hn
  tfae_finish

/-- Direct positive answer to Das (`arXiv:2611.36043v1`) Problem 7.1:
for every positive integer `n`, there exists a finite non-cyclic group of order `n` with property
`D` if and only if there exists a finite non-nilpotent group of order `n`. -/
theorem das_problem_7_1 {n : ℕ} (hn : n ≠ 0) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G) ↔
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ ¬ Group.IsNilpotent G) :=
  (problem7_1_tfae hn).out 1 2

/-- Explicit arithmetic characterization of orders `n ≥ 1` admitting a non-cyclic property-`D`
group. -/
theorem hasPropertyD_noncyclic_order_iff {n : ℕ} (hn : n ≠ 0) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G) ↔
    PazderskiCondition n :=
  (problem7_1_tfae hn).out 1 3

end PropertyD
