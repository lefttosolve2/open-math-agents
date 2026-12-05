import OMAStatements.S_mo_392102

open Module Set Matrix OMA.S_mo_392102
open scoped TensorProduct Matrix

theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  classical
  intro S R _ _ d b σ
  let A := embeddingMatrix b σ
  let e := b.baseChange R
  let F := evaluateAll b σ
  have hcoords (t : R ⊗[ℤ] S) : F t = A *ᵥ e.equivFun t := by
    ext i
    simp [F, evaluateAll, A, embeddingMatrix, e, Basis.constr_apply_fintype, mulVec, dotProduct,
      mul_comm]
  constructor
  · intro r s i
    change F (r ⊗ₜ[ℤ] s) i = σ i s * r
    rw [hcoords]
    have h := congrArg (σ i) (b.sum_repr s)
    simp only [map_sum, map_zsmul] at h
    rw [← h, Finset.sum_mul]
    simp only [A, embeddingMatrix, mulVec, dotProduct, of_apply, e, Basis.equivFun_apply,
      Basis.baseChange_repr_tmul]
    congr 1 with j
    simp only [zsmul_eq_mul]
    ring
  · intro hreg y
    change y ∈ range F ↔ ∀ i, A.det ∣ (A.adjugate *ᵥ y) i
    have hrange : range F = range (A *ᵥ ·) := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨e.equivFun t, (hcoords t).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨e.equivFun.symm x, by rw [hcoords, LinearEquiv.apply_symm_apply]⟩
    rw [hrange]
    constructor
    · rintro ⟨x, rfl⟩ i
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
      exact ⟨x i, rfl⟩
    · intro h
      choose x hx using h
      have he : A.adjugate *ᵥ y = A.det • x := funext hx
      have hy := congrArg (A *ᵥ ·) he
      rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul] at hy
      exact ⟨x, funext fun i => (hreg (congrFun hy i)).symm⟩
