import OMAStatements.S_mo_360814

namespace OMA.P_mo_360814

open OMA.S_mo_360814

theorem solution : type_of% @OMA.S_mo_360814.main := by
  intro p _ L _ _ η r χ hχ
  let φ : (L →ₐ[ℚ] AlgebraicClosure ℚ) → (L ≃ₐ[ℚ] L) := fun x =>
    AlgEquiv.ofBijective (x.restrictNormal L)
      ⟨(x.restrictNormal L).injective,
        (LinearMap.injective_iff_surjective (f := (x.restrictNormal L).toLinearMap)).mp
          (x.restrictNormal L).injective⟩
  have hφ_apply : ∀ (x : L →ₐ[ℚ] AlgebraicClosure ℚ) (a : L),
      ((φ x a : L) : AlgebraicClosure ℚ) = x a := fun x a =>
    AlgHom.restrictNormal_commutes x L a
  have hφ_comp : ∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (x : L →ₐ[ℚ] AlgebraicClosure ℚ),
      φ (g.symm.toAlgHom.comp x) = (g.restrictNormal L)⁻¹ * φ x := by
    intro g x
    apply AlgEquiv.ext
    intro a
    apply Subtype.ext
    rw [hφ_apply]
    change g.symm (x a) = (((g.restrictNormal L)⁻¹ (φ x a) : L) : AlgebraicClosure ℚ)
    rw [← hφ_apply x a]
    have hg : g (((g.restrictNormal L)⁻¹ (φ x a) : L) : AlgebraicClosure ℚ) = (φ x a : AlgebraicClosure ℚ) := by
      have hcomm := AlgEquiv.restrictNormal_commutes g L ((g.restrictNormal L)⁻¹ (φ x a))
      simpa using hcomm.symm
    exact g.injective (by rw [g.apply_symm_apply, hg])
  let f : (L →ₐ[ℚ] AlgebraicClosure ℚ) → ℚ_[p] := fun x => ((η (φ x)⁻¹ : ℚ_[p]ˣ) : ℚ_[p])
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    have hval := congrFun hf0 L.val
    have hne : ((η (φ L.val)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ≠ 0 := Units.ne_zero _
    exact hne hval
  · intro g x
    dsimp only [f]
    rw [hφ_comp g x, mul_inv_rev, inv_inv, map_mul, Units.val_mul, hχ g, Units.val_mul]
    ring

end OMA.P_mo_360814

theorem OMA.solution : type_of% @OMA.S_mo_360814.main :=
  OMA.P_mo_360814.solution
