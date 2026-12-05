import OMAStatements.S_mo_177678
open OMA.S_mo_177678
open scoped BigOperators
open FreeAbelianGroup
namespace OMAAux_S_mo_177678
open FreeAbelianGroup
theorem main_aux : ∀ (G : Type) [Group G] [Finite G] (K : Subgroup G)
    (b : K × K → Additive ℂˣ), Cocycle b →
    let j := (QuotientAddGroup.mk' (relations G)).comp
      (FreeAbelianGroup.map fun p : K × K => ((p.1 : G), (p.2 : G)))
    j.ker ≤ (FreeAbelianGroup.lift b).ker ↔
      ∃ a : G × G → Additive ℂˣ, Cocycle a ∧
        ∃ c : K → Additive ℂˣ, ∀ x y : K,
          a ((x : G), (y : G)) - b (x, y) = c x + c y - c (x * y)  := by
  intro G _ _ K b hb j
  have hdiv : ∀ (n : ℤ), n ≠ 0 → ∀ z : Additive ℂˣ, ∃ w : Additive ℂˣ, n • w = z := by
    intro n hn z
    have key : ∀ m : ℕ, 0 < m → ∀ u : ℂˣ, ∃ v : ℂˣ, v ^ m = u := by
      intro m hm u
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) hm
      have hv0 : v ≠ 0 := by
        intro h0
        rw [h0, zero_pow hm.ne'] at hv
        exact u.ne_zero hv.symm
      exact ⟨Units.mk0 v hv0, Units.ext (by simpa using hv)⟩
    rcases Int.lt_or_lt_of_ne hn with h | h
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
      obtain ⟨v, hv⟩ := key m (by omega) (Additive.toMul z)⁻¹
      refine ⟨Additive.ofMul v, ?_⟩
      rw [hm, neg_smul, natCast_zsmul]
      apply Additive.toMul.injective
      rw [toMul_neg, toMul_nsmul]
      change (v ^ m)⁻¹ = Additive.toMul z
      rw [hv, inv_inv]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.natAbs, by omega⟩
      obtain ⟨v, hv⟩ := key m (by omega) (Additive.toMul z)
      refine ⟨Additive.ofMul v, ?_⟩
      rw [hm, natCast_zsmul]
      exact Additive.toMul.injective hv
  choose root hroot using hdiv
  have : DivisibleBy (Additive ℂˣ) ℤ :=
    { div := fun z n => if hn : n = 0 then 0 else root n hn z
      div_zero := fun z => dif_pos rfl
      div_cancel := fun {n} z hn => by
        change n • (if hn : n = 0 then 0 else root n hn z) = z
        rw [dif_neg hn]
        exact hroot n hn z }
  have hj : ∀ p : K × K, j (of p) = QuotientAddGroup.mk' (OMA.S_mo_177678.relations G)
      (of ((p.1 : G), (p.2 : G))) := by
    intro p
    change QuotientAddGroup.mk' _ (FreeAbelianGroup.map _ (of p)) = _
    rw [map_of_apply]
  constructor
  · intro hker
    set φ : j.range →+ Additive ℂˣ :=
      (QuotientAddGroup.lift j.ker (FreeAbelianGroup.lift b) hker).comp
        (QuotientAddGroup.quotientKerEquivRange j).symm.toAddMonoidHom with hφ
    have hφj : ∀ z, φ ⟨j z, ⟨z, rfl⟩⟩ = FreeAbelianGroup.lift b z := by
      intro z
      have e : (QuotientAddGroup.quotientKerEquivRange j).symm ⟨j z, ⟨z, rfl⟩⟩
          = (z : _ ⧸ j.ker) := by
        rw [AddEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      rw [hφ]
      change QuotientAddGroup.lift j.ker (FreeAbelianGroup.lift b) hker
        ((QuotientAddGroup.quotientKerEquivRange j).symm ⟨j z, ⟨z, rfl⟩⟩) = _
      rw [e]
      rfl
    obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
      j.range.subtype Subtype.val_injective φ
    set a : G × G → Additive ℂˣ := fun p =>
      h (QuotientAddGroup.mk' (OMA.S_mo_177678.relations G) (of p)) with ha
    refine ⟨a, fun x y z => ?_, 0, fun x y => ?_⟩
    · have hr : of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))
          ∈ OMA.S_mo_177678.relations G :=
        AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
      have h0 : QuotientAddGroup.mk' (OMA.S_mo_177678.relations G)
          (of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 hr
      have h1 := congrArg h h0
      rw [map_zero, map_sub, map_add, map_add, map_sub, map_add, map_add, sub_eq_zero] at h1
      exact h1
    · have e : a ((x : G), (y : G)) = b (x, y) := by
        have h1 : a ((x : G), (y : G)) = h (j (of (x, y))) := by rw [hj]
        have h2 := DFunLike.congr_fun hh ⟨j (of (x, y)), ⟨_, rfl⟩⟩
        change h (j (of (x, y))) = φ ⟨j (of (x, y)), ⟨_, rfl⟩⟩ at h2
        rw [h1, h2, hφj, lift_apply_of]
      simp [e]
  · rintro ⟨a, ha, c, hc⟩ z hz
    rw [AddMonoidHom.mem_ker] at hz ⊢
    set ι : K × K → G × G := fun p => ((p.1 : G), (p.2 : G)) with hι
    have hrel : FreeAbelianGroup.map ι z ∈ OMA.S_mo_177678.relations G :=
      (QuotientAddGroup.eq_zero_iff _).1 hz
    have h1 : OMA.S_mo_177678.relations G ≤ (FreeAbelianGroup.lift a).ker := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro r ⟨x, y, w, rfl⟩
      change FreeAbelianGroup.lift a _ = 0
      simp only [map_sub, map_add, lift_apply_of]
      rw [ha x y w, sub_self]
    let dG : FreeAbelianGroup (G × G) →+ FreeAbelianGroup G :=
      FreeAbelianGroup.lift fun p => of p.1 + of p.2 - of (p.1 * p.2)
    let dK : FreeAbelianGroup (K × K) →+ FreeAbelianGroup K :=
      FreeAbelianGroup.lift fun p => of p.1 + of p.2 - of (p.1 * p.2)
    have h2 : OMA.S_mo_177678.relations G ≤ dG.ker := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro r ⟨x, y, w, rfl⟩
      change dG _ = 0
      simp only [dG, map_sub, map_add, lift_apply_of, mul_assoc]
      abel
    have h3 : dG.comp (FreeAbelianGroup.map ι)
        = (FreeAbelianGroup.map (fun k : K => (k : G))).comp dK := by
      refine FreeAbelianGroup.lift.symm.injective (funext fun p => ?_)
      change dG (FreeAbelianGroup.map ι (of p)) = FreeAbelianGroup.map (fun k : K => (k : G)) (dK (of p))
      simp only [dG, dK, hι, map_of_apply, lift_apply_of, map_add, map_sub, Subgroup.coe_mul]
    have h4 : dK z = 0 := by
      classical
      let r : G → K := fun g => if hg : g ∈ K then ⟨g, hg⟩ else 1
      have hr : (FreeAbelianGroup.map r).comp (FreeAbelianGroup.map (fun k : K => (k : G)))
          = AddMonoidHom.id _ := by
        refine FreeAbelianGroup.lift.symm.injective (funext fun k => ?_)
        change FreeAbelianGroup.map r (FreeAbelianGroup.map (fun k : K => (k : G)) (of k)) = of k
        rw [map_of_apply, map_of_apply]
        simp [r]
      have h5 : FreeAbelianGroup.map (fun k : K => (k : G)) (dK z) = 0 := by
        have := DFunLike.congr_fun h3 z
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at this
        rw [← this]
        exact h2 hrel
      have := DFunLike.congr_fun hr (dK z)
      rw [AddMonoidHom.comp_apply, h5, map_zero] at this
      exact this.symm
    have h6 : FreeAbelianGroup.lift b = (FreeAbelianGroup.lift a).comp (FreeAbelianGroup.map ι)
        - (FreeAbelianGroup.lift c).comp dK := by
      refine FreeAbelianGroup.lift.symm.injective (funext fun p => ?_)
      obtain ⟨x, y⟩ := p
      change FreeAbelianGroup.lift b (of (x, y))
        = FreeAbelianGroup.lift a (FreeAbelianGroup.map ι (of (x, y)))
          - FreeAbelianGroup.lift c (dK (of (x, y)))
      simp only [dK, hι, map_of_apply, lift_apply_of, map_add, map_sub]
      rw [← hc x y]
      abel
    rw [h6, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h4, map_zero,
      sub_zero]
    exact h1 hrel
end OMAAux_S_mo_177678

theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by exact @OMAAux_S_mo_177678.main_aux
