module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Property D for Finite Groups: Definitions and Core Toolkit

This module formalizes Definition 1.1, Lemma 2.1 (parts 1, 3, 4), Theorem 5.1 (Case 1, in the
strengthened form of Remark 5.2), and Corollary 5.3 from Angsuman Das,
*Finite groups with no two normal subgroups of the same order*, arXiv:2611.36043v1 (2026).

A finite group `G` has *property D* (`HasPropertyD G`) if any two normal subgroups of `G` with the
same cardinality are equal.
-/

set_option autoImplicit false

@[expose] public section

namespace PropertyD

/-- A finite group `G` has property `D` (Das, Definition 1.1; earlier studied by Marius Tărnăuceanu,
2005, MR 2360443 / Zbl 1469.20021) if distinct normal subgroups have distinct cardinalities.
This predicate is intended for `[Finite G]`; on infinite groups `Nat.card` maps every infinite
subgroup to `0`. -/
def HasPropertyD (G : Type*) [Group G] : Prop :=
  ∀ N₁ N₂ : Subgroup G, N₁.Normal → N₂.Normal → Nat.card N₁ = Nat.card N₂ → N₁ = N₂

/-- Pazderski's arithmetic condition for the existence of a non-nilpotent finite group of order `n`:
there exist distinct primes `p, q ∣ n` and `1 ≤ k ≤ v_p(n)` with `q ∣ p^k - 1`. -/
def PazderskiCondition (n : ℕ) : Prop :=
  ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n ∧
    1 ≤ k ∧ k ≤ n.factorization p ∧ q ∣ p ^ k - 1

/-- Preimage of a normal subgroup along a group homomorphism is normal. -/
theorem normal_comap {G H : Type*} [Group G] [Group H] (f : G →* H)
    {N : Subgroup H} (hN : N.Normal) : (N.comap f).Normal :=
  ⟨fun x hx g => by
    change f (g * x * g⁻¹) ∈ N
    rw [map_mul, map_mul, map_inv]
    exact hN.conj_mem (f x) hx (f g)⟩

/-- Image of a normal subgroup along a surjective group homomorphism is normal. -/
theorem normal_map_of_surjective {G H : Type*} [Group G] [Group H]
    {f : G →* H} (hf : Function.Surjective f) {N : Subgroup G} (hN : N.Normal) :
    (N.map f).Normal :=
  ⟨fun _ hy h => by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hf h
    refine ⟨g * x * g⁻¹, hN.conj_mem x hx g, ?_⟩
    rw [map_mul, map_mul, map_inv]⟩

/-- Property `D` is preserved by group isomorphisms. -/
theorem hasPropertyD_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : HasPropertyD G) : HasPropertyD H := by
  intro N₁ N₂ hN₁ hN₂ hcard
  have hc : ∀ N : Subgroup H, Nat.card (N.comap e.toMonoidHom) = Nat.card N := fun N =>
    Nat.card_congr
      { toFun := fun x => ⟨e x.1, x.2⟩
        invFun := fun y => ⟨e.symm y.1, by change e (e.symm y.1) ∈ N; simp [y.2]⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  have heq : N₁.comap e.toMonoidHom = N₂.comap e.toMonoidHom :=
    hG _ _ (normal_comap e.toMonoidHom hN₁) (normal_comap e.toMonoidHom hN₂)
      (by rw [hc N₁, hc N₂, hcard])
  ext y
  have hmem : e.symm y ∈ N₁.comap e.toMonoidHom ↔ e.symm y ∈ N₂.comap e.toMonoidHom := by
    rw [heq]
  simpa using hmem

/-- Property `D` passes to quotients by normal subgroups (Das, Lemma 2.1(1)). -/
theorem hasPropertyD_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hG : HasPropertyD G) : HasPropertyD (G ⧸ N) := by
  intro M₁ M₂ hM₁ hM₂ hcard
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hcard_comap : ∀ M : Subgroup (G ⧸ N),
      Nat.card (M.comap π) = Nat.card M * Nat.card N := by
    intro M
    let f : M.comap π →* M :=
      { toFun := fun x => ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := hπ q
      exact ⟨⟨g, hq⟩, rfl⟩
    have hker : Nat.card f.ker = Nat.card N := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, by
            have hx : π x.1.1 = 1 := congrArg Subtype.val x.2
            exact (QuotientGroup.eq_one_iff _).mp hx⟩
          invFun := fun y => ⟨⟨y.1, by
            change π y.1 ∈ M
            have hy : π y.1 = 1 := (QuotientGroup.eq_one_iff _).mpr y.2
            rw [hy]; exact M.one_mem⟩, Subtype.ext ((QuotientGroup.eq_one_iff _).mpr y.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hquot : Nat.card ((M.comap π) ⧸ f.ker) = Nat.card M :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [hquot, hker] at hlag
    exact hlag
  have heq : M₁.comap π = M₂.comap π :=
    hG _ _ (normal_comap π hM₁) (normal_comap π hM₂)
      (by rw [hcard_comap M₁, hcard_comap M₂, hcard])
  ext q
  obtain ⟨g, rfl⟩ := hπ q
  change g ∈ M₁.comap π ↔ g ∈ M₂.comap π
  rw [heq]

/-- Property `D` passes along any surjective homomorphism of finite groups. -/
theorem hasPropertyD_of_surjective {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) (hG : HasPropertyD G) : HasPropertyD H :=
  hasPropertyD_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)
    (hasPropertyD_quotient f.ker hG)

/-- In a finite cyclic group, any two subgroups of the same cardinality are equal. -/
theorem subgroup_eq_of_card_eq_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let d := Nat.card H₁
  have hd_pos : 0 < d := Nat.card_pos
  let S : Finset G := Finset.univ.filter (fun x => x ^ d = 1)
  have hS_le : S.card ≤ d := IsCyclic.card_pow_eq_one_le hd_pos
  have h_eq_S : ∀ H : Subgroup G, Nat.card H = d →
      Finset.univ.filter (fun x : G => x ∈ H) = S := by
    intro H hHd
    let _ : Fintype H := Fintype.ofFinite H
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpow : (⟨x, hx.2⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
      rw [← Nat.card_eq_fintype_card, hHd] at hpow
      exact congrArg Subtype.val hpow
    · have hc : (Finset.univ.filter (fun x : G => x ∈ H)).card = Nat.card H := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hc, hHd]
      exact hS_le
  have h1 := h_eq_S H₁ rfl
  have h2 := h_eq_S H₂ hcard.symm
  ext x
  have hx := congrArg (fun T : Finset G => x ∈ T) (h1.trans h2.symm)
  simpa using hx

/-- Every finite cyclic group has property `D`. -/
theorem hasPropertyD_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    HasPropertyD G :=
  fun _ _ _ _ hcard => subgroup_eq_of_card_eq_of_isCyclic hcard

/-- Every proper subgroup of a finite group is contained in a maximal proper subgroup (`IsCoatom`). -/
theorem exists_le_isCoatom_of_lt_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H < ⊤) : ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M := by
  classical
  let S : Set (Subgroup G) := {K | H ≤ K ∧ K < ⊤}
  let Sf : Finset (Subgroup G) := (Set.toFinite S).toFinset
  have hne : Sf.Nonempty := ⟨H, (Set.Finite.mem_toFinset _).mpr ⟨le_rfl, hH⟩⟩
  obtain ⟨M, hMSf, hMmax⟩ := Finset.exists_max_image Sf (fun K => Nat.card K) hne
  have hMS : M ∈ S := (Set.Finite.mem_toFinset _).mp hMSf
  refine ⟨M, hMS.1, hMS.2.ne, ?_⟩
  intro K hMK
  by_contra hK
  have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr hK
  have hKSf : K ∈ Sf := (Set.Finite.mem_toFinset _).mpr ⟨hMS.1.trans hMK.le, hKlt⟩
  have hcard_le : Nat.card K ≤ Nat.card M := hMmax K hKSf
  have hcard_lt : Nat.card M < Nat.card K := by
    let _ : Fintype M := Fintype.ofFinite M
    let _ : Fintype K := Fintype.ofFinite K
    have hss : (M : Set G) ⊂ (K : Set G) := hMK
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Set.card_lt_card hss
  omega

/-- A finite `p`-group with property `D` is cyclic (first half of Das, Lemma 2.1(4)). -/
theorem isCyclic_of_isPGroup_hasPropertyD {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p G) (hD : HasPropertyD G) : IsCyclic G := by
  by_cases htriv : Subsingleton G
  · infer_instance
  · have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp htriv
    have hbot : (⊥ : Subgroup G) < ⊤ := bot_lt_top
    have hnilp : Group.IsNilpotent G := hP.isNilpotent
    have hcoatom : ∀ M : Subgroup G, IsCoatom M → M.Normal ∧ Nat.card M * p = Nat.card G := by
      intro M hM
      have hMnorm : M.Normal :=
        ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3 rfl rfl).mp hnilp M hM
      refine ⟨hMnorm, ?_⟩
      have hQ : IsPGroup p (G ⧸ M) := hP.to_quotient M
      have hMne : M ≠ ⊤ := hM.1
      have hQnt : Nontrivial (G ⧸ M) := by
        rw [nontrivial_iff_exists_ne (1 : G ⧸ M)]
        have : ∃ g : G, g ∉ M := by
          by_contra hall
          push Not at hall
          exact hMne (eq_top_iff.mpr fun g _ => hall g)
        obtain ⟨g, hg⟩ := this
        exact ⟨QuotientGroup.mk g, fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩
      obtain ⟨k, hk⟩ := hQ.exists_card_eq
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hk
        exact (Finite.one_lt_card (α := G ⧸ M)).ne' hk
      have hpdvd : p ∣ Nat.card (G ⧸ M) := by
        rw [hk]
        exact dvd_pow_self p hk0
      let _ : Fintype (G ⧸ M) := Fintype.ofFinite (G ⧸ M)
      rw [Nat.card_eq_fintype_card] at hpdvd
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hpdvd
      let K : Subgroup G := (Subgroup.zpowers x).comap (QuotientGroup.mk' M)
      have hMK : M < K := by
        refine lt_of_le_of_ne ?_ ?_
        · intro g hg
          change QuotientGroup.mk' M g ∈ Subgroup.zpowers x
          have h1 : QuotientGroup.mk' M g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
          rw [h1]
          exact (Subgroup.zpowers x).one_mem
        · intro heq
          obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M x
          have hgK : g ∈ K := by
            change QuotientGroup.mk' M g ∈ Subgroup.zpowers x
            rw [hg]
            exact Subgroup.mem_zpowers x
          rw [← heq] at hgK
          have hx1 : x = 1 := by
            rw [← hg]
            exact (QuotientGroup.eq_one_iff g).mpr hgK
          rw [hx1, orderOf_one] at hx
          exact hp.out.ne_one hx.symm
      have hKtop : K = ⊤ := hM.2 K hMK
      have hztop : Subgroup.zpowers x = ⊤ := by
        ext q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
        have hgK : g ∈ K := hKtop ▸ Subgroup.mem_top g
        simpa [K] using hgK
      have hcardQ : Nat.card (G ⧸ M) = p := by
        have h1 : Nat.card (Subgroup.zpowers x) = Nat.card (G ⧸ M) := by
          rw [hztop]
          exact Nat.card_congr (Equiv.Set.univ _)
        rw [← h1, Nat.card_zpowers, hx]
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup M
      rw [hcardQ, mul_comm] at hlag
      exact hlag.symm
    obtain ⟨M₀, _, hM₀⟩ := exists_le_isCoatom_of_lt_top hbot
    have huniq : ∀ M : Subgroup G, IsCoatom M → M = M₀ := by
      intro M hM
      obtain ⟨hMn, hMc⟩ := hcoatom M hM
      obtain ⟨hM₀n, hM₀c⟩ := hcoatom M₀ hM₀
      have hcard : Nat.card M = Nat.card M₀ :=
        Nat.eq_of_mul_eq_mul_right hp.out.pos (hMc.trans hM₀c.symm)
      exact hD M M₀ hMn hM₀n hcard
    have hex : ∃ x : G, x ∉ M₀ := by
      by_contra hall
      push Not at hall
      exact hM₀.1 (eq_top_iff.mpr fun g _ => hall g)
    obtain ⟨x, hx⟩ := hex
    have htop : Subgroup.zpowers x = ⊤ := by
      by_contra hne
      obtain ⟨M, hle, hM⟩ := exists_le_isCoatom_of_lt_top (lt_top_iff_ne_top.mpr hne)
      rw [huniq M hM] at hle
      exact hx (hle (Subgroup.mem_zpowers x))
    exact ⟨x, fun g => by
      have : g ∈ Subgroup.zpowers x := htop ▸ Subgroup.mem_top g
      simpa [Subgroup.mem_zpowers_iff] using this⟩

/-- A finite product of cyclic groups of pairwise coprime cardinalities is cyclic. -/
theorem isCyclic_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] {Gs : ι → Type*}
    [∀ i, Group (Gs i)] [∀ i, Finite (Gs i)]
    (hcyc : ∀ i, IsCyclic (Gs i))
    (hcop : ∀ i j, i ≠ j → (Nat.card (Gs i)).Coprime (Nat.card (Gs j))) :
    IsCyclic (∀ i, Gs i) := by
  classical
  have hfinset : ∀ s : Finset ι, IsCyclic (∀ i : s, Gs i.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : Subsingleton (∀ i : (∅ : Finset ι), Gs i.1) :=
        ⟨fun _ _ => funext fun i => absurd i.2 (Finset.notMem_empty _)⟩
      infer_instance
    | @insert a t ha ih =>
      let e : (∀ i : (insert a t : Finset ι), Gs i.1) ≃* (Gs a × ∀ i : t, Gs i.1) :=
        { toFun := fun f => (f ⟨a, Finset.mem_insert_self a t⟩,
            fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i =>
            if h : i.1 = a then h.symm ▸ p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun f => by
            funext ⟨i, hi⟩
            by_cases h : i = a
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨x, g⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨i, hi⟩
              have hne : i ≠ a := fun h => ha (h ▸ hi)
              simp [hne]
          map_mul' := fun _ _ => rfl }
      have hcard_t : Nat.card (∀ i : t, Gs i.1) = ∏ i ∈ t, Nat.card (Gs i) := by
        rw [Nat.card_pi]
        exact Finset.prod_coe_sort t (fun i => Nat.card (Gs i))
      have hcop_at : (Nat.card (Gs a)).Coprime (Nat.card (∀ i : t, Gs i.1)) := by
        rw [hcard_t]
        exact Nat.Coprime.prod_right fun i hi => hcop a i (fun h => ha (h ▸ hi))
      have hprod : IsCyclic (Gs a × ∀ i : t, Gs i.1) :=
        Group.isCyclic_prod_iff.mpr ⟨hcyc a, ih, hcop_at⟩
      exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  let eAll : (∀ i : (Finset.univ : Finset ι), Gs i.1) ≃* (∀ i, Gs i) :=
    { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      invFun := fun f i => f i.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have := hfinset Finset.univ
  exact isCyclic_of_surjective eAll.toMonoidHom eAll.surjective

/-- Every finite nilpotent group with property `D` is cyclic (Das, Lemma 2.1(4)). -/
theorem isCyclic_of_isNilpotent_hasPropertyD {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hD : HasPropertyD G) : IsCyclic G := by
  classical
  have ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 5 rfl rfl).mp ‹_›
  let ι := (Nat.card G).primeFactors
  have hP_uniq : ∀ p : ι, Nonempty (Sylow p.1 G) := fun p => by
    have : Fact (p.1).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact ⟨Classical.arbitrary (Sylow p.1 G)⟩
  let P0 : ∀ p : ι, Sylow p.1 G := fun p => Classical.choice (hP_uniq p)
  have hsub : ∀ p : ι, Subsingleton (Sylow p.1 G) := by
    intro p
    have : Fact (p.1).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact ⟨fun P Q => by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
      exact (Sylow.smul_eq_of_normal (P := P)).symm⟩
  let e' : (∀ p : ι, (↑(P0 p) : Subgroup G)) ≃* G :=
    (MulEquiv.piCongrRight fun p =>
      { toFun := fun x Q => ⟨x.1, (Subsingleton.elim (P0 p) Q) ▸ x.2⟩
        invFun := fun f => f (P0 p)
        left_inv := fun _ => rfl
        right_inv := fun f => by
          funext Q
          obtain rfl := Subsingleton.elim (P0 p) Q
          rfl
        map_mul' := fun _ _ => by
          funext Q
          obtain rfl := Subsingleton.elim (P0 p) Q
          rfl }).trans e
  have hcyc : ∀ p : ι, IsCyclic (↑(P0 p) : Subgroup G) := by
    intro p
    have : Fact (p.1).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let proj : G →* (↑(P0 p) : Subgroup G) := (Pi.evalMonoidHom _ p).comp e'.symm.toMonoidHom
    have hsurj : Function.Surjective proj := by
      intro x
      let f : ∀ q : ι, (↑(P0 q) : Subgroup G) := fun q =>
        if h : q = p then h ▸ x else 1
      refine ⟨e' f, ?_⟩
      simp [proj, f]
    have hDp : HasPropertyD (↑(P0 p) : Subgroup G) := hasPropertyD_of_surjective proj hsurj hD
    exact isCyclic_of_isPGroup_hasPropertyD (P0 p).isPGroup' hDp
  have hcop : ∀ p q : ι, p ≠ q →
      (Nat.card (↑(P0 p) : Subgroup G)).Coprime (Nat.card (↑(P0 q) : Subgroup G)) := by
    intro p q hpq
    have hp : (p.1).Prime := Nat.prime_of_mem_primeFactors p.2
    have hq : (q.1).Prime := Nat.prime_of_mem_primeFactors q.2
    have : Fact (p.1).Prime := ⟨hp⟩
    have : Fact (q.1).Prime := ⟨hq⟩
    obtain ⟨kp, hkp⟩ := (P0 p).isPGroup'.exists_card_eq
    obtain ⟨kq, hkq⟩ := (P0 q).isPGroup'.exists_card_eq
    rw [hkp, hkq]
    have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    exact ((Nat.coprime_primes hp hq).mpr hne).pow kp kq
  have := isCyclic_pi_of_pairwise_coprime hcyc hcop
  exact isCyclic_of_surjective e'.toMonoidHom e'.surjective

/-- The center of a finite group with property `D` is cyclic (Das, Lemma 2.1(3)). -/
theorem isCyclic_center_of_hasPropertyD {G : Type*} [Group G] [Finite G]
    (hD : HasPropertyD G) : IsCyclic (Subgroup.center G) := by
  have hDZ : HasPropertyD (Subgroup.center G) := by
    intro H₁ H₂ _ _ hcard
    let K₁ : Subgroup G := H₁.map (Subgroup.center G).subtype
    let K₂ : Subgroup G := H₂.map (Subgroup.center G).subtype
    have hKnorm : ∀ H : Subgroup (Subgroup.center G),
        (H.map (Subgroup.center G).subtype).Normal := by
      intro H
      constructor
      rintro _ ⟨⟨z, hz⟩, hHz, rfl⟩ g
      change g * z * g⁻¹ ∈ H.map (Subgroup.center G).subtype
      have hcomm : g * z * g⁻¹ = z := by
        rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
      rw [hcomm]
      exact ⟨⟨z, hz⟩, hHz, rfl⟩
    have hKcard : ∀ H : Subgroup (Subgroup.center G),
        Nat.card (H.map (Subgroup.center G).subtype) = Nat.card H := fun H =>
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).toEquiv.symm
    have hKeq : K₁ = K₂ := hD K₁ K₂ (hKnorm H₁) (hKnorm H₂) (by rw [hKcard H₁, hKcard H₂, hcard])
    ext ⟨z, hz⟩
    have hmem : z ∈ K₁ ↔ z ∈ K₂ := by rw [hKeq]
    constructor
    · intro h1
      have : z ∈ K₂ := hmem.mp ⟨⟨z, hz⟩, h1, rfl⟩
      obtain ⟨⟨w, hw⟩, hw2, hwz⟩ := this
      change w = z at hwz
      subst hwz
      exact hw2
    · intro h2
      have : z ∈ K₁ := hmem.mpr ⟨⟨z, hz⟩, h2, rfl⟩
      obtain ⟨⟨w, hw⟩, hw1, hwz⟩ := this
      change w = z at hwz
      subst hwz
      exact hw1
  have hnilpZ : Group.IsNilpotent (Subgroup.center G) :=
    ((Group.isNilpotent_of_finite_tfae (G := Subgroup.center G)).out 3 1 rfl rfl).mp
      fun H _ => Subgroup.normal_of_isMulCommutative H
  exact isCyclic_of_isNilpotent_hasPropertyD hDZ

/-- Normal Hall subgroup extension theorem (Das, Theorem 5.1 Case 1 / Remark 5.2):
if `N ⊴ G` is a normal Hall subgroup (`gcd(|N|, |G/N|) = 1`), `G/N` has property `D`, and normal
subgroups of `G` contained in `N` have pairwise distinct cardinalities, then `G` has property `D`. -/
theorem hasPropertyD_of_normal_hall {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    (hHall : (Nat.card N).Coprime (Nat.card (G ⧸ N)))
    (hQ : HasPropertyD (G ⧸ N))
    (hN : ∀ L₁ L₂ : Subgroup G, L₁.Normal → L₂.Normal → L₁ ≤ N → L₂ ≤ N →
      Nat.card L₁ = Nat.card L₂ → L₁ = L₂) :
    HasPropertyD G := by
  intro K₁ K₂ hK₁ hK₂ hcard
  let π := QuotientGroup.mk' N
  have hsplit : ∀ K : Subgroup G,
      Nat.card K = Nat.card (K ⊓ N : Subgroup G) * Nat.card (K.map π) := by
    intro K
    let f : K →* K.map π :=
      { toFun := fun x => ⟨π x.1, Subgroup.mem_map_of_mem π x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hker : Nat.card f.ker = Nat.card (K ⊓ N : Subgroup G) :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.1.2, (QuotientGroup.eq_one_iff _).mp
            (congrArg Subtype.val x.2)⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext ((QuotientGroup.eq_one_iff _).mpr y.2.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hquot : Nat.card (K ⧸ f.ker) = Nat.card (K.map π) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [hquot, hker, mul_comm] at hlag
    exact hlag
  have hdvdN : ∀ K : Subgroup G, Nat.card (K ⊓ N : Subgroup G) ∣ Nat.card N := fun K =>
    Subgroup.card_dvd_of_le inf_le_right
  have hdvdQ : ∀ K : Subgroup G, Nat.card (K.map π) ∣ Nat.card (G ⧸ N) := fun K =>
    Subgroup.card_subgroup_dvd_card (K.map π)
  have hprod_eq : Nat.card (K₁ ⊓ N : Subgroup G) * Nat.card (K₁.map π) =
      Nat.card (K₂ ⊓ N : Subgroup G) * Nat.card (K₂.map π) := by
    rw [← hsplit K₁, ← hsplit K₂, hcard]
  have hcard_inf : Nat.card (K₁ ⊓ N : Subgroup G) = Nat.card (K₂ ⊓ N : Subgroup G) := by
    apply Nat.dvd_antisymm
    · have hcop : (Nat.card (K₁ ⊓ N : Subgroup G)).Coprime (Nat.card (K₂.map π)) :=
        hHall.coprime_dvd_left (hdvdN K₁) |>.coprime_dvd_right (hdvdQ K₂)
      exact hcop.dvd_of_dvd_mul_right ⟨Nat.card (K₁.map π), hprod_eq.symm⟩
    · have hcop : (Nat.card (K₂ ⊓ N : Subgroup G)).Coprime (Nat.card (K₁.map π)) :=
        hHall.coprime_dvd_left (hdvdN K₂) |>.coprime_dvd_right (hdvdQ K₁)
      exact hcop.dvd_of_dvd_mul_right ⟨Nat.card (K₂.map π), hprod_eq⟩
  have hcard_map : Nat.card (K₁.map π) = Nat.card (K₂.map π) := by
    have hpos : 0 < Nat.card (K₁ ⊓ N : Subgroup G) := Nat.card_pos
    rw [hcard_inf] at hprod_eq
    exact Nat.eq_of_mul_eq_mul_left (hcard_inf ▸ hpos) hprod_eq
  have hinf_eq : K₁ ⊓ N = K₂ ⊓ N :=
    hN (K₁ ⊓ N) (K₂ ⊓ N) (Subgroup.normal_inf_normal K₁ N) (Subgroup.normal_inf_normal K₂ N)
      inf_le_right inf_le_right hcard_inf
  have hmap_norm : ∀ K : Subgroup G, K.Normal → (K.map π).Normal := fun _ hK =>
    normal_map_of_surjective (QuotientGroup.mk'_surjective N) hK
  have hmap_eq : K₁.map π = K₂.map π :=
    hQ (K₁.map π) (K₂.map π) (hmap_norm K₁ hK₁) (hmap_norm K₂ hK₂) hcard_map
  have hle : ∀ (A B : Subgroup G), A.Normal → B.Normal →
      A ⊓ N = B ⊓ N → A.map π = B.map π → A ≤ B := by
    intro A B hAn hBn hAB_inf hAB_map x hxA
    let _ : Fintype (A.map π) := Fintype.ofFinite (A.map π)
    let _ : Fintype N := Fintype.ofFinite N
    let k := Nat.card (A.map π)
    let m := Nat.card N
    have hxk : x ^ k ∈ B := by
      have hpow : (⟨π x, Subgroup.mem_map_of_mem π hxA⟩ : A.map π) ^ Fintype.card (A.map π) = 1 :=
        pow_card_eq_one
      rw [← Nat.card_eq_fintype_card] at hpow
      have hπxk : π (x ^ k) = 1 := by
        rw [map_pow]
        exact congrArg Subtype.val hpow
      have hmemN : x ^ k ∈ N := (QuotientGroup.eq_one_iff _).mp hπxk
      have hmemA : x ^ k ∈ A := A.pow_mem hxA k
      have hmemInf : x ^ k ∈ B ⊓ N := hAB_inf ▸ ⟨hmemA, hmemN⟩
      exact hmemInf.1
    have hxm : x ^ m ∈ B := by
      have hπx : π x ∈ B.map π := hAB_map ▸ Subgroup.mem_map_of_mem π hxA
      obtain ⟨b, hbB, hπb⟩ := hπx
      have hbn : b⁻¹ * x ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change π (b⁻¹ * x) = 1
        rw [map_mul, map_inv, hπb, inv_mul_cancel]
      have hx_eq : x = b * (b⁻¹ * x) := (mul_inv_cancel_left b x).symm
      let πB := QuotientGroup.mk' B
      have hπBb : πB b = 1 := (QuotientGroup.eq_one_iff b).mpr hbB
      have hπBx : πB x = πB (b⁻¹ * x) := by
        conv_lhs => rw [hx_eq]
        rw [map_mul, hπBb, one_mul]
      have hpowN : (⟨b⁻¹ * x, hbn⟩ : N) ^ Fintype.card N = 1 := pow_card_eq_one
      rw [← Nat.card_eq_fintype_card] at hpowN
      have hbnm : (b⁻¹ * x) ^ m = 1 := congrArg Subtype.val hpowN
      have hπBxm : πB (x ^ m) = 1 := by
        rw [map_pow, hπBx, ← map_pow, hbnm, map_one]
      exact (QuotientGroup.eq_one_iff _).mp hπBxm
    have hcop_km : k.Coprime m := (hHall.coprime_dvd_right (hdvdQ A)).symm
    have hbez : (1 : ℤ) = (k : ℤ) * Int.gcdA k m + (m : ℤ) * Int.gcdB k m := by
      have h := Int.gcd_eq_gcd_ab (k : ℤ) (m : ℤ)
      rw [Int.gcd_natCast_natCast, hcop_km.gcd_eq_one, Nat.cast_one] at h
      exact h
    let a : ℤ := Int.gcdA k m
    let b : ℤ := Int.gcdB k m
    have hx_decomp : x = (x ^ k) ^ a * (x ^ m) ^ b := by
      rw [← zpow_natCast x k, ← zpow_natCast x m, ← zpow_mul, ← zpow_mul, ← zpow_add]
      have hexp : (k : ℤ) * a + (m : ℤ) * b = 1 := hbez.symm
      rw [hexp, zpow_one]
    rw [hx_decomp]
    exact B.mul_mem (B.zpow_mem hxk a) (B.zpow_mem hxm b)
  exact le_antisymm (hle K₁ K₂ hK₁ hK₂ hinf_eq hmap_eq) (hle K₂ K₁ hK₂ hK₁ hinf_eq.symm hmap_eq.symm)

/-- Direct product of coprime-order property-`D` groups has property `D` (Das, Corollary 5.3). -/
theorem hasPropertyD_prod_of_coprime {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hcop : (Nat.card G).Coprime (Nat.card H))
    (hG : HasPropertyD G) (hH : HasPropertyD H) : HasPropertyD (G × H) := by
  let N : Subgroup (G × H) := (MonoidHom.inr G H).range
  have hNnorm : N.Normal := by
    constructor
    rintro _ ⟨h, rfl⟩ ⟨g', h'⟩
    refine ⟨h' * h * h'⁻¹, ?_⟩
    ext <;> simp
  let eN : H ≃* N :=
    MulEquiv.ofBijective ((MonoidHom.inr G H).rangeRestrict)
      ⟨fun h₁ h₂ heq => by simpa using congrArg (fun x => x.1.2) heq,
       fun ⟨_, ⟨h, rfl⟩⟩ => ⟨h, rfl⟩⟩
  let eQ : (G × H) ⧸ N ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq (by
      ext ⟨g, h⟩
      constructor
      · rintro ⟨h', hh'⟩
        have hg : (1 : G) = g := congrArg Prod.fst hh'
        change g = 1
        exact hg.symm
      · intro hg
        change g = 1 at hg
        refine ⟨h, ?_⟩
        ext <;> simp [hg])).trans
      (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst G H) Prod.fst_surjective)
  have hcardN : Nat.card N = Nat.card H := (Nat.card_congr eN.toEquiv).symm
  have hcardQ : Nat.card ((G × H) ⧸ N) = Nat.card G := Nat.card_congr eQ.toEquiv
  refine hasPropertyD_of_normal_hall N (by rw [hcardN, hcardQ]; exact hcop.symm)
    (hasPropertyD_of_mulEquiv eQ.symm hG) ?_
  intro L₁ L₂ hL₁ hL₂ hle₁ hle₂ hcard
  have hDN : HasPropertyD N := hasPropertyD_of_mulEquiv eN hH
  have hsub : ∀ L : Subgroup (G × H), L ≤ N → Nat.card (L.subgroupOf N) = Nat.card L := by
    intro L hLN
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hLN y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsub_norm : ∀ L : Subgroup (G × H), L.Normal → (L.subgroupOf N).Normal :=
    fun _ hL => normal_comap N.subtype hL
  have heq_sub : L₁.subgroupOf N = L₂.subgroupOf N :=
    hDN (L₁.subgroupOf N) (L₂.subgroupOf N) (hsub_norm L₁ hL₁) (hsub_norm L₂ hL₂)
      (by rw [hsub L₁ hle₁, hsub L₂ hle₂, hcard])
  ext x
  constructor
  · intro hx
    have : ⟨x, hle₁ hx⟩ ∈ L₂.subgroupOf N := heq_sub ▸ hx
    exact this
  · intro hx
    have : ⟨x, hle₂ hx⟩ ∈ L₁.subgroupOf N := heq_sub.symm ▸ hx
    exact this

end PropertyD
