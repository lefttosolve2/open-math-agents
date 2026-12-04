import OMAStatements.S_mo_352366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352366.main := by
  intro V E _ _ _ _ src tgt w
  -- signed incidence matrix: `A φ = grad φ` and `Aᵀ u = div u`
  let A : Matrix E V ℝ := fun e v =>
    (if tgt e = v then (1 : ℝ) else 0) - (if src e = v then (1 : ℝ) else 0)
  have hgrad : ∀ φ : V → ℝ, A.mulVec φ = OMA.S_mo_352366.grad src tgt φ := by
    intro φ
    funext e
    simp [A, OMA.S_mo_352366.grad, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  have hdiv : ∀ (u : E → ℝ) (v : V),
      OMA.S_mo_352366.div src tgt u v = (A.transpose.mulVec u) v := by
    intro u v
    show (∑ e, if tgt e = v then u e else 0) - (∑ e, if src e = v then u e else 0) =
      ∑ e, A.transpose v e * u e
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    show _ = ((if tgt e = v then (1 : ℝ) else 0) - (if src e = v then (1 : ℝ) else 0)) * u e
    split_ifs <;> ring
  -- normal equations are always solvable: range (Aᵀ A) = range Aᵀ
  have hr : LinearMap.range (A.transpose * A).mulVecLin = LinearMap.range A.transpose.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      exact ⟨A.mulVec x, by simp⟩
    · have h1 : (A.transpose * A).rank = A.rank := Matrix.rank_transpose_mul_self A
      have h2 : A.transpose.rank = A.rank := Matrix.rank_transpose A
      have h3 : (A.transpose * A).rank = A.transpose.rank := by rw [h1, h2]
      exact h3
  have hmem : A.transpose.mulVec w ∈ LinearMap.range (A.transpose * A).mulVecLin := by
    rw [hr]
    exact ⟨w, rfl⟩
  obtain ⟨φ, hφ⟩ := hmem
  have hφ' : A.transpose.mulVec (A.mulVec φ) = A.transpose.mulVec w := by
    rw [Matrix.mulVec_mulVec]
    exact hφ
  refine ⟨w - A.mulVec φ, A.mulVec φ, ?_, ?_, (sub_add_cancel w (A.mulVec φ)).symm⟩
  · show ∀ v : V, OMA.S_mo_352366.div src tgt (w - A.mulVec φ) v = 0
    intro v
    rw [hdiv, Matrix.mulVec_sub, hφ']
    simp
  · show ∃ φ' : V → ℝ, A.mulVec φ = OMA.S_mo_352366.grad src tgt φ'
    exact ⟨φ, hgrad φ⟩
