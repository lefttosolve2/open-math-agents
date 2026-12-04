import OMAStatements.S_mo_435903
import Mathlib

/-!
Witness: m = s = 2, r = 3, n = 2, A 0 = diag (1, 0, 1), A 1 = diag (0, 1, 1), B 0 = 1, B 1 = -1.
The loss is a sum of eight squares. It never vanishes: with P the rank one matrix x₃ y₃ᵀ,
1 - P and -1 - P would both have rank at most one, forcing tr P = 1 and tr P = -1.
But the loss of an explicit family (X_ε, Y_ε) equals 2 ε², so no pair attains the infimum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435903.main := by
  obtain ⟨A, hA⟩ : ∃ A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ,
      A = ![Matrix.diagonal ![1, 0, 1], Matrix.diagonal ![0, 1, 1]] := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, B = ![1, -1] := ⟨_, rfl⟩
  have hexp : ∀ (X : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ),
      OMA.S_mo_435903.loss A B X Y =
        (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1) ^ 2 + (X 0 0 * Y 0 1 + X 0 2 * Y 2 1) ^ 2 +
        (X 1 0 * Y 0 0 + X 1 2 * Y 2 0) ^ 2 + (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1) ^ 2 +
        (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1) ^ 2 + (X 0 1 * Y 1 1 + X 0 2 * Y 2 1) ^ 2 +
        (X 1 1 * Y 1 0 + X 1 2 * Y 2 0) ^ 2 + (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1) ^ 2 := by
    intro X Y
    simp [OMA.S_mo_435903.loss, hA, hB, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply]
    ring
  have pos : ∀ (X : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ),
      0 < OMA.S_mo_435903.loss A B X Y := by
    intro X Y
    rw [hexp]
    by_contra hle
    rw [not_lt] at hle
    have z : ∀ t : ℝ, t ^ 2 ≤ 0 → t = 0 := fun t ht =>
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm ht (sq_nonneg t))
    have s1 := sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1)
    have s2 := sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1)
    have s3 := sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0)
    have s4 := sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1)
    have s5 := sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1)
    have s6 := sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1)
    have s7 := sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0)
    have s8 := sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1)
    have e1 := z _ (by linarith : (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1) ^ 2 ≤ 0)
    have e2 := z _ (by linarith : (X 0 0 * Y 0 1 + X 0 2 * Y 2 1) ^ 2 ≤ 0)
    have e3 := z _ (by linarith : (X 1 0 * Y 0 0 + X 1 2 * Y 2 0) ^ 2 ≤ 0)
    have e4 := z _ (by linarith : (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1) ^ 2 ≤ 0)
    have f1 := z _ (by linarith : (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 + 1) ^ 2 ≤ 0)
    have f2 := z _ (by linarith : (X 0 1 * Y 1 1 + X 0 2 * Y 2 1) ^ 2 ≤ 0)
    have f3 := z _ (by linarith : (X 1 1 * Y 1 0 + X 1 2 * Y 2 0) ^ 2 ≤ 0)
    have f4 := z _ (by linarith : (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + 1) ^ 2 ≤ 0)
    have g1 : 1 - X 0 2 * Y 2 0 - X 1 2 * Y 2 1 = 0 := by
      linear_combination (-(X 1 0 * Y 0 1)) * e1 - (1 - X 0 2 * Y 2 0) * e4 +
        (X 1 0 * Y 0 0) * e2 - (X 0 2 * Y 2 1) * e3
    have g2 : 1 + X 0 2 * Y 2 0 + X 1 2 * Y 2 1 = 0 := by
      linear_combination (-(X 1 1 * Y 1 1)) * f1 + (1 + X 0 2 * Y 2 0) * f4 +
        (X 1 1 * Y 1 0) * f2 - (X 0 2 * Y 2 1) * f3
    linarith
  refine ⟨2, 3, 2, 2, A, B, ?_, ?_⟩
  · intro i j k h
    rw [hA]
    fin_cases i
    · exact Matrix.diagonal_apply_ne _ h
    · exact Matrix.diagonal_apply_ne _ h
  · rintro ⟨X, Y, hXY⟩
    have hL := pos X Y
    obtain ⟨ε, hε, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ^ 2 < OMA.S_mo_435903.loss A B X Y :=
      ⟨min 1 (OMA.S_mo_435903.loss A B X Y / 4), lt_min one_pos (by linarith), by
        nlinarith [min_le_left 1 (OMA.S_mo_435903.loss A B X Y / 4),
          min_le_right 1 (OMA.S_mo_435903.loss A B X Y / 4),
          lt_min one_pos (by linarith : (0 : ℝ) < OMA.S_mo_435903.loss A B X Y / 4)]⟩
    have hval : OMA.S_mo_435903.loss A B !![1, 1, 1; -ε, ε, 0]
        !![1, -1 / ε; -1, -1 / ε; 0, 1 / ε] = 2 * ε ^ 2 := by
      rw [hexp]
      have hεi : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
      show (1 * 1 + 1 * 0 - 1) ^ 2 + (1 * (-1 / ε) + 1 * (1 / ε)) ^ 2 +
        (-ε * 1 + 0 * 0) ^ 2 + (-ε * (-1 / ε) + 0 * (1 / ε) - 1) ^ 2 +
        (1 * (-1) + 1 * 0 + 1) ^ 2 + (1 * (-1 / ε) + 1 * (1 / ε)) ^ 2 +
        (ε * (-1) + 0 * 0) ^ 2 + (ε * (-1 / ε) + 0 * (1 / ε) + 1) ^ 2 = 2 * ε ^ 2
      linear_combination 2 * (ε * (1 / ε) - 1) * hεi
    have := hXY !![1, 1, 1; -ε, ε, 0] !![1, -1 / ε; -1, -1 / ε; 0, 1 / ε]
    linarith
