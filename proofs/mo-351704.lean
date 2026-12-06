import OMAStatements.S_mo_351704

/-!
Proof of the Frattini quotient criterion for solvability of automorphism groups of finite p-groups:
1. Because `frattini G` is characteristic, every automorphism of `G` descends to an automorphism
   of `G ⧸ frattini G`, defining `ρ : MulAut G →* MulAut (G ⧸ frattini G)`.
2. The kernel `ρ.ker` acts freely on the set of sections `G ⧸ frattini G → G` lifting the
   quotient map, by the nongenerating property of `frattini G`.
3. Counting sections via cosets of `frattini G` shows their cardinality is a power of `p`,
   so `ρ.ker` is a `p`-group, hence nilpotent and solvable, yielding solvability equivalence.
-/

namespace MO351704Proof

open Subgroup

lemma characteristic_comap_eq {G : Type*} [Group G] (H : Subgroup G) [H.Characteristic]
    (α : MulAut G) : H.comap α.toMonoidHom = H :=
  (characteristic_iff_comap_eq.mp inferInstance) α

noncomputable def frattiniQuotAut {G : Type*} [Group G] (α : MulAut G) :
    MulAut (G ⧸ frattini G) where
  toFun := QuotientGroup.map (frattini G) (frattini G) α.toMonoidHom
    (le_of_eq (characteristic_comap_eq (frattini G) α).symm)
  invFun := QuotientGroup.map (frattini G) (frattini G) α.symm.toMonoidHom
    (le_of_eq (characteristic_comap_eq (frattini G) α.symm).symm)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp only [QuotientGroup.map_mk, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulEquiv.symm_apply_apply]
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp only [QuotientGroup.map_mk, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulEquiv.apply_symm_apply]
  map_mul' := (QuotientGroup.map (frattini G) (frattini G) α.toMonoidHom
    (le_of_eq (characteristic_comap_eq (frattini G) α).symm)).map_mul

noncomputable def frattiniHom (G : Type*) [Group G] :
    MulAut G →* MulAut (G ⧸ frattini G) where
  toFun := frattiniQuotAut
  map_one' := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp [frattiniQuotAut, QuotientGroup.map_mk]
  map_mul' α β := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp [frattiniQuotAut, QuotientGroup.map_mk]

lemma frattiniHom_apply_mk {G : Type*} [Group G] (α : MulAut G) (x : G) :
    frattiniHom G α (QuotientGroup.mk x) = QuotientGroup.mk (α x) := by
  simp [frattiniHom, frattiniQuotAut, QuotientGroup.map_mk]

abbrev Section (G : Type*) [Group G] :=
  ∀ q : G ⧸ frattini G, {x : G // QuotientGroup.mk x = q}

noncomputable def kerSmul {G : Type*} [Group G] (a : (frattiniHom G).ker) (f : Section G) :
    Section G :=
  fun q => ⟨a.1 (f q).1, by
    rw [← frattiniHom_apply_mk a.1 (f q).1]
    have ha : frattiniHom G a.1 = 1 := a.2
    rw [ha]
    simpa using (f q).2⟩

lemma kerSmul_one {G : Type*} [Group G] (f : Section G) :
    kerSmul (1 : (frattiniHom G).ker) f = f := by
  funext q
  ext
  rfl

lemma kerSmul_mul {G : Type*} [Group G] (a b : (frattiniHom G).ker) (f : Section G) :
    kerSmul (a * b) f = kerSmul a (kerSmul b f) := by
  funext q
  ext
  rfl

lemma kerSmul_free {G : Type*} [Group G] [Finite G]
    {a : (frattiniHom G).ker} {f : Section G} (h : kerSmul a f = f) : a = 1 := by
  let K : Subgroup G := MonoidHom.eqLocus a.1.toMonoidHom (MonoidHom.id G)
  have hsup : K ⊔ frattini G = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let y : G := (f (QuotientGroup.mk x)).1
    have hy_fix : a.1 y = y :=
      congrArg (fun g : Section G => (g (QuotientGroup.mk x)).1) h
    have hyK : y ∈ K := hy_fix
    have hmk : (QuotientGroup.mk y : G ⧸ frattini G) = QuotientGroup.mk x :=
      (f (QuotientGroup.mk x)).2
    have hdiff : y⁻¹ * x ∈ frattini G := QuotientGroup.eq.mp hmk
    have hx : x = y * (y⁻¹ * x) := by group
    rw [hx]
    exact mul_mem ((le_sup_left : K ≤ K ⊔ frattini G) hyK)
      ((le_sup_right : frattini G ≤ K ⊔ frattini G) hdiff)
  have htop : K = ⊤ := frattini_nongenerating hsup
  ext x
  have hxK : x ∈ K := htop ▸ Subgroup.mem_top x
  exact hxK

noncomputable def cosetEquivFrattini {G : Type*} [Group G] (q : G ⧸ frattini G) :
    frattini G ≃ {x : G // QuotientGroup.mk x = q} where
  toFun h := ⟨q.out * h.1, by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq',
      (QuotientGroup.eq_one_iff h.1).mpr h.2, mul_one]⟩
  invFun x := ⟨q.out⁻¹ * x.1, by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.out_eq', x.2, inv_mul_cancel]⟩
  left_inv h := by
    ext
    simp
  right_inv x := by
    ext
    simp

end MO351704Proof

theorem OMA.solution : type_of% @OMA.S_mo_351704.main := by
  intro p hp G _ _ hG
  have : Fact p.Prime := ⟨hp⟩
  classical
  let : Fintype G := Fintype.ofFinite G
  let ρ := MO351704Proof.frattiniHom G
  have hker : IsPGroup p ρ.ker := by
    let : MulAction ρ.ker (MO351704Proof.Section G) :=
      { smul := MO351704Proof.kerSmul
        one_smul := MO351704Proof.kerSmul_one
        mul_smul := MO351704Proof.kerSmul_mul }
    let : Fintype (G ⧸ frattini G) := Fintype.ofFinite _
    let : Fintype ρ.ker := Fintype.ofFinite _
    let : Fintype (frattini G) := Fintype.ofFinite _
    have hcard_dvd : Nat.card ρ.ker ∣ Nat.card (MO351704Proof.Section G) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      let R := MulAction.orbitRel ρ.ker (MO351704Proof.Section G)
      let π : MO351704Proof.Section G → Quotient R := Quotient.mk R
      have hsum : Fintype.card (MO351704Proof.Section G) =
          ∑ q : Quotient R, Fintype.card {f : MO351704Proof.Section G // π f = q} := by
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr (Equiv.sigmaFiberEquiv π).symm
      have hfiber : ∀ q : Quotient R,
          Fintype.card {f : MO351704Proof.Section G // π f = q} = Fintype.card ρ.ker := by
        intro q
        symm
        refine Fintype.card_congr (Equiv.ofBijective
          (fun a : ρ.ker => (⟨a • q.out, (Quotient.sound (show R (a • q.out) q.out from
            MulAction.orbitRel_apply.mpr ⟨a, rfl⟩)).trans
            (Quotient.out_eq q)⟩ :
            {f : MO351704Proof.Section G // π f = q})) ⟨?_, ?_⟩)
        · intro a b hab
          have hab' : a • q.out = b • q.out := congrArg Subtype.val hab
          have h1 : (a⁻¹ * b) • q.out = q.out := by
            rw [mul_smul, ← hab', inv_smul_smul]
          exact eq_of_inv_mul_eq_one (MO351704Proof.kerSmul_free h1)
        · rintro ⟨f, hf⟩
          have hrel : R f q.out := Quotient.exact (hf.trans (Quotient.out_eq q).symm)
          rw [MulAction.orbitRel_apply] at hrel
          rcases hrel with ⟨a, ha⟩
          exact ⟨a, Subtype.ext ha⟩
      rw [hsum]
      simp [hfiber, Finset.sum_const, smul_eq_mul]
    have hsec_card : Nat.card (MO351704Proof.Section G) =
        (Nat.card (frattini G)) ^ (Nat.card (G ⧸ frattini G)) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      dsimp only [MO351704Proof.Section]
      rw [Fintype.card_pi]
      have hcoset : ∀ q : G ⧸ frattini G,
          Fintype.card {x : G // QuotientGroup.mk x = q} = Fintype.card (frattini G) :=
        fun q => Fintype.card_congr (MO351704Proof.cosetEquivFrattini q).symm
      simp [hcoset]
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup (frattini G))
    rw [hsec_card, hk, ← pow_mul] at hcard_dvd
    exact isPGroup_iff_card_dvd_pow.mpr ⟨k * Nat.card (G ⧸ frattini G), hcard_dvd⟩
  refine ⟨ρ, MO351704Proof.frattiniHom_apply_mk, hker, ?_⟩
  constructor
  · intro _
    exact Group.isSolvable_of_surjective ρ.rangeRestrict_surjective
  · intro _
    have : Finite ρ.ker := inferInstance
    have : Group.IsNilpotent ρ.ker := hker.isNilpotent
    exact Group.isSolvable_of_ker_le_range ρ.ker.subtype ρ.rangeRestrict (by
      intro α hα
      simp only [MonoidHom.mem_ker] at hα
      have hα' : ρ α = 1 := by
        ext q
        exact congrArg (fun f : ρ.range => f.1 q) hα
      exact ⟨⟨α, hα'⟩, rfl⟩)
