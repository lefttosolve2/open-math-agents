import OMAStatements.S_mo_130128

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_130128.main := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then 1/4 else -1/4
  have h02ne : (0 : Fin 3) ≠ 2 := by decide
  have h12ne : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · change Aᴴ = A
      ext i j
      rw [Matrix.conjTranspose_apply, star_trivial]
      simp only [A]
      simp only [eq_comm (a := j) (b := i), or_comm (a := j = 0) (b := i = 0)]
    · intro x hx
      have he : star x ⬝ᵥ (A *ᵥ x) =
          ((x 0)^2 + (x 1)^2 + (x 2)^2) / 2 +
          (((x 0 + x 1)^2 + (x 0 + x 2)^2 + (x 1 - x 2)^2) / 4) := by
        norm_num [dotProduct, Matrix.mulVec, A, Fin.sum_univ_three, h02ne, h12ne, Ne.symm h02ne, Ne.symm h12ne]
        ring
      rw [he]
      have hs : 0 < (x 0)^2 + (x 1)^2 + (x 2)^2 := by
        by_contra! h
        apply hx
        funext i
        have h₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
        have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
        have h₂ : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        fin_cases i <;> assumption
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 1 - x 2)]
  · intro i
    fin_cases i <;> norm_num [A]
  · rintro ⟨r, hr, M, d, h⟩
    interval_cases r
    · have h01 := congrFun (congrFun h (0 : Fin 3)) (1 : Fin 3)
      norm_num [A, Matrix.mul_apply, Matrix.diagonal_apply_ne] at h01
    · have h01 := congrFun (congrFun h (0 : Fin 3)) (1 : Fin 3)
      have h02 := congrFun (congrFun h (0 : Fin 3)) (2 : Fin 3)
      have h12 := congrFun (congrFun h (1 : Fin 3)) (2 : Fin 3)
      norm_num [A, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_one, h02ne, h12ne, Ne.symm h02ne, Ne.symm h12ne] at h01 h02 h12
      have hpos : 0 ≤ (M 0 0 * M 1 0 * M 2 0)^2 := sq_nonneg _
      have he : (M 0 0 * M 1 0 * M 2 0)^2 =
          (M 0 0 * M 1 0) * (M 0 0 * M 2 0) * (M 1 0 * M 2 0) := by ring
      rw [he, ← h01, ← h02, ← h12] at hpos
      norm_num at hpos
