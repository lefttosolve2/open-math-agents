import OMAStatements.S_mo_382140

open OMA.S_mo_382140
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382140.main) := by
  intro h
  let y : Fin 2 → ℝ := ![0, 4]
  let x : Fin 2 → ℝ := ![1 / 2, 7 / 2]
  let s : Fin 3 → ℝ := ![0, 1, 4]
  have hx : ∀ z, tvObjective y x 1 ≤ tvObjective y z 1 := by
    intro z
    simp [tvObjective, y, x, Fin.sum_univ_two]
    have hab := le_abs_self (z 1 - z 0)
    nlinarith [sq_nonneg (z 0 - 1 / 2), sq_nonneg (z 1 - 7 / 2)]
  have hs : tube y 1 s := by
    have hlast : Fin.last 2 = (2 : Fin 3) := rfl
    norm_num [hlast, tube, cumulative, y, s, Fin.sum_univ_two, Fin.forall_fin_succ]
    rfl
  have hshort := (h 2 y x 1 (by norm_num)).mp hx |>.2 s hs
  norm_num [length, cumulative, x, s, Fin.sum_univ_two] at hshort
  have h₁ : Real.sqrt (5 / 4 : ℝ) > 11 / 10 := by
    rw [show (11 / 10 : ℝ) = Real.sqrt ((11 / 10 : ℝ)^2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt <;> norm_num
  have h₂ : Real.sqrt (53 / 4 : ℝ) > 18 / 5 := by
    rw [show (18 / 5 : ℝ) = Real.sqrt ((18 / 5 : ℝ)^2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt <;> norm_num
  have h₃ : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ)^2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt <;> norm_num
  have h₄ : Real.sqrt 10 < (16 / 5 : ℝ) := by
    rw [show (16 / 5 : ℝ) = Real.sqrt ((16 / 5 : ℝ)^2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt <;> norm_num
  norm_num at h₁ h₂ h₃ h₄
  linarith
