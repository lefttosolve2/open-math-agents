import OMAStatements.S_mo_347975
import Mathlib

/-!
Pick a local inverse `e.symm` of `q` near a preimage of `b`, and divide by `r` in `V`: on
`U := e.target` the map `s u := q (r⁻¹ • e.symm u)` is continuous with `r • s u = u`.
Then `x ↦ (f x, (-s (f x)) +ᵥ x)` is a homeomorphism `f ⁻¹' U ≃ₜ U × f ⁻¹' {0}` with
inverse `(u, z) ↦ s u +ᵥ z`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_347975.main := by
  intro V J E _ _ _ _ _ q hq onto _ _ _ r hr f hf hdet b
  obtain ⟨v, hv⟩ := onto b
  obtain ⟨e, hve, hqe⟩ := hq v
  have hbU : b ∈ e.target := by
    rw [← hv, congrFun hqe v]
    exact e.map_source hve
  let s : J → J := fun u => q ((r : ℂ)⁻¹ • e.symm u)
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hs : ∀ u ∈ e.target, r • s u = u := by
    intro u hu
    show r • q ((r : ℂ)⁻¹ • e.symm u) = u
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hr0, one_smul,
      congrFun hqe, e.right_inv hu]
  have hsc : ContinuousOn s e.target :=
    hq.continuous.comp_continuousOn
      ((continuous_const_smul _).comp_continuousOn e.continuousOn_symm)
  have hf0 : ∀ x : E, f x ∈ e.target → f ((-s (f x)) +ᵥ x) = 0 := by
    intro x hx
    rw [hdet, smul_neg, hs _ hx, neg_add_cancel]
  have hfu : ∀ u ∈ e.target, ∀ z : E, f z = 0 → f (s u +ᵥ z) = u := by
    intro u hu z hz
    rw [hdet, hs u hu, hz, add_zero]
  let t : (f ⁻¹' e.target) ≃ₜ (e.target × {z : E // f z = 0}) :=
    { toFun := fun x => (⟨f x, x.2⟩, ⟨(-s (f x)) +ᵥ (x : E), hf0 x x.2⟩)
      invFun := fun p => ⟨s p.1 +ᵥ (p.2 : E),
        show f _ ∈ e.target by rw [hfu _ p.1.2 _ p.2.2]; exact p.1.2⟩
      left_inv := fun x => Subtype.ext (by simp only [vadd_vadd, add_neg_cancel, zero_vadd])
      right_inv := fun p => by
        have h := hfu _ p.1.2 _ p.2.2
        exact Prod.ext (Subtype.ext h)
          (Subtype.ext (by simp only [h, vadd_vadd, neg_add_cancel, zero_vadd]))
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (hf.comp continuous_subtype_val).subtype_mk _
        · exact (((hsc.comp_continuous (hf.comp continuous_subtype_val)
            fun x => x.2).neg).vadd continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((hsc.comp_continuous (continuous_subtype_val.comp continuous_fst)
          fun p => p.1.2).vadd (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  exact ⟨e.target, e.open_target, hbU, t, fun _ => rfl⟩
