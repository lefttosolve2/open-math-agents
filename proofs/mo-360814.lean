import OMAStatements.S_mo_360814
import Mathlib

/-!
Every embedding `x : L → ℚ̄` restricts to an automorphism `σ_x` of the normal field `L`, and
`σ_{g⁻¹ ∘ x} = (g|_L)⁻¹ σ_x`. Take `f x := η(σ_x)⁻¹`, a unit, hence nonzero; the twisted
equivariance then follows from `χ g = η(g|_L) · cyc(g)^r` by a computation in the commutative
group of units of `ℚ_[p]`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_360814.main := by
  intro p _ L _ _ η r χ hχ
  have K : ∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : L →ₐ[ℚ] AlgebraicClosure ℚ),
      (g.symm.toAlgHom.comp x).restrictNormal' L = (g.restrictNormal L)⁻¹ * x.restrictNormal' L := by
    intro g x
    apply AlgEquiv.ext
    intro y
    apply (algebraMap L (AlgebraicClosure ℚ)).injective
    have hsymm : ∀ z : L, algebraMap L (AlgebraicClosure ℚ) ((g.restrictNormal L).symm z) =
        g.symm (algebraMap L (AlgebraicClosure ℚ) z) := fun z => by
      rw [AlgEquiv.eq_symm_apply, ← AlgEquiv.restrictNormal_commutes, AlgEquiv.apply_symm_apply]
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, hsymm]
    simp [AlgHom.restrictNormal']
  refine ⟨fun x => ((η (x.restrictNormal' L))⁻¹ : ℚ_[p]ˣ), ?_, ?_⟩
  · intro hf
    exact Units.ne_zero _ (congrFun hf L.val)
  · intro g x
    have hu : OMA.S_mo_360814.cyc p g ^ r * (η ((g.symm.toAlgHom.comp x).restrictNormal' L))⁻¹ =
        χ g * (η (x.restrictNormal' L))⁻¹ := by
      rw [K g x, hχ g, map_mul, map_inv, mul_inv_rev, inv_inv]
      ac_rfl
    have := congrArg (fun u : ℚ_[p]ˣ => (u : ℚ_[p])) hu
    simpa only [Units.val_mul] using this
