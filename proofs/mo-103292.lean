import OMAStatements.S_mo_103292

-- Shorter proof: @Masselorc. Earlier constructions: @ivillar and @artnoage.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-103292.lean
-- The scalar weight is now the continuous function 1 + norm(x).
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_103292.main := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e : E := EuclideanSpace.single 0 1
  let F (x : E) : E := (1 + ‖x‖) • (x - 2 • e)
  refine ⟨2, le_rfl, Set.univ, isClosed_univ, convex_univ, by simp, F, ?_, ?_⟩
  · refine ⟨1, one_pos, ?_⟩
    intro x _ y _ h
    simp only [F, real_inner_smul_left, one_mul] at h ⊢
    have hxy := (mul_nonneg_iff_of_pos_left (by positivity : 0 < 1 + ‖x‖)).mp h
    have hsplit :
        ⟪y - 2 • e, y - x⟫ = ⟪x - 2 • e, y - x⟫ + ‖y - x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (y - x), ← inner_add_left]
      congr 1
      abel
    rw [hsplit]
    nlinarith [mul_nonneg (norm_nonneg y) (add_nonneg hxy (sq_nonneg ‖y - x‖))]
  · rintro ⟨γ, hγ, hm⟩
    have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one 0
    have hF : F e = F 0 := by simp [F, he] <;> module
    have h := hm 0 (by simp) e (by simp)
    simp [hF, he] at h
    linarith
