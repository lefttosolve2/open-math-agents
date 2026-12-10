import OMAStatements.S_mo_392414
import Mathlib

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_392414.main := by
  intro E F _ _ _ _ _ _ D hD sV tV hsV htV
  obtain ⟨s, hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hDs : ∀ u, D (s u) = u := fun u => by
    have := congrArg (fun L => L u) hs; simpa using this
  let bF := Module.finBasis ℝ F
  let bK := Module.finBasis ℝ D.ker
  let eqv : E ≃ₗ[ℝ] F × D.ker :=
    { toFun := fun v => (D v, ⟨v - s (D v), by simp [hDs]⟩)
      map_add' := fun a b => by ext <;> simp; abel
      map_smul' := fun c a => by ext <;> simp [smul_sub]
      invFun := fun p => s p.1 + p.2
      left_inv := fun v => by simp
      right_inv := fun p => by ext <;> simp [hDs] }
  let bE : Basis (Fin (finrank ℝ F) ⊕ Fin (finrank ℝ D.ker)) ℝ E := (bF.prod bK).map eqv.symm
  have hdet : ∀ (v : Fin (finrank ℝ F) → E) (w : Fin (finrank ℝ D.ker) → D.ker),
      bE.det (Sum.elim v (fun i => (w i : E))) = bF.det (D ∘ v) * bK.det w := by
    intro v w
    rw [Basis.det_apply, Basis.det_apply, Basis.det_apply]
    have hmat : bE.toMatrix (Sum.elim v (fun i => (w i : E))) =
        Matrix.fromBlocks (bF.toMatrix (D ∘ v)) 0
          (Matrix.of fun r i => bK.repr (eqv (v i)).2 r) (bK.toMatrix w) := by
      ext (r | r) (i | i)
      · simp [bE, Basis.toMatrix_apply, Basis.prod_repr_inl, eqv, Matrix.fromBlocks_apply₁₁]
      · simp [bE, Basis.toMatrix_apply, Basis.prod_repr_inl, eqv, Matrix.fromBlocks_apply₁₂]
      · simp [bE, Basis.toMatrix_apply, Basis.prod_repr_inr, Matrix.fromBlocks_apply₂₁]
      · simp [bE, Basis.toMatrix_apply, Basis.prod_repr_inr, eqv, Matrix.fromBlocks_apply₂₂]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂]
  set c := sV bE with hc
  set t := tV bF with ht
  have hc0 : c ≠ 0 := by
    intro h0; apply hsV
    rw [AlternatingMap.eq_smul_basis_det bE sV, ← hc, h0, zero_smul]
  have ht0 : t ≠ 0 := by
    intro h0; apply htV
    rw [AlternatingMap.eq_smul_basis_det bF tV, ← ht, h0, zero_smul]
  have hsV' : ∀ v w, sV (Sum.elim v (fun i => (w i : E))) = c * (bF.det (D ∘ v) * bK.det w) := by
    intro v w
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det bE sV]
    rw [AlternatingMap.smul_apply, hdet, smul_eq_mul]
  have htV' : ∀ u, tV u = t * bF.det u := by
    intro u
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det bF tV]
    rw [AlternatingMap.smul_apply, smul_eq_mul]
  refine ⟨(c / t) • bK.det, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (fun f => f bK) h0
    simp only [AlternatingMap.smul_apply, Basis.det_self, smul_eq_mul, mul_one,
      AlternatingMap.zero_apply] at this
    exact div_ne_zero hc0 ht0 this
  · intro v w
    rw [hsV', htV', AlternatingMap.smul_apply, smul_eq_mul]
    field_simp
  · rintro φ ⟨-, hφ⟩
    ext w
    have h1 := hφ (s ∘ bF) w
    have hDsb : D ∘ (s ∘ bF) = bF := by funext i; simp [hDs]
    rw [hsV', htV', hDsb, Basis.det_self] at h1
    rw [AlternatingMap.smul_apply, smul_eq_mul]
    field_simp
    linarith [h1]
