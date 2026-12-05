import OMAStatements.S_mo_347975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347975.main := by
  intro V J E _ _ _ _ _ q hq onto _ _ _ r hr f hf law b
  obtain ⟨v, hv⟩ := onto b
  obtain ⟨a, ha, eq⟩ := hq v
  have hcont : Continuous q := hq.continuous
  let U := a.target
  have hb : b ∈ U := by rw [← hv]; rw [eq]; exact a.map_source ha
  let s : U → J := fun y => q ((r : ℂ)⁻¹ • a.symm y)
  have hs : Continuous s := hcont.comp (continuous_const.smul a.continuousOn_symm.domRestrict)
  have root (y : U) : r • s y = y.val := by
    dsimp [s]
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0), one_smul, eq]
    exact a.right_inv y.property
  let base : (f ⁻¹' U) → U := fun x => ⟨f x, x.property⟩
  have hc : Continuous base := (hf.comp continuous_subtype_val).subtype_mk _
  refine ⟨U, a.open_target, hb, ⟨⟨fun x => (base x, ⟨(-s (base x)) +ᵥ x.val, ?_⟩), fun y => ⟨s y.1 +ᵥ y.2.val, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
  · rw [law, neg_nsmul, root]; exact neg_add_cancel _
  · change f _ ∈ U
    rw [law, root, y.2.property, add_zero]; exact y.1.property
  · intro x; apply Subtype.ext; exact vadd_neg_vadd _ _
  · intro y
    have h : f (s y.1 +ᵥ y.2.val) = y.1.val := by rw [law, root, y.2.property, add_zero]
    have mem : f (s y.1 +ᵥ y.2.val) ∈ U := by rw [h]; exact y.1.property
    have base_eq : base (⟨s y.1 +ᵥ y.2.val, mem⟩ : f ⁻¹' U) = y.1 := Subtype.ext h
    apply Prod.ext
    · exact base_eq
    · apply Subtype.ext
      change -s (base _) +ᵥ (s y.1 +ᵥ y.2.val) = _
      rw [base_eq, vadd_vadd, neg_add_cancel, zero_vadd]
  · exact hc.prodMk (((hs.comp hc).neg.vadd continuous_subtype_val).subtype_mk _)
  · exact ((hs.comp continuous_fst).vadd (continuous_subtype_val.comp continuous_snd)).subtype_mk _
