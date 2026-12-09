import OMAStatements.S_mse_2583526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2583526.main := by
  intro x h1 hr
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have bounds : ∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ x n ∧ x n ≤ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; exact ⟨le_refl _, hs2⟩
    | succ k hk ih =>
      rw [hr k hk]
      constructor
      · exact Real.sqrt_le_sqrt (by linarith [ih.1])
      · exact (Real.sqrt_le_sqrt (by linarith [ih.2] : 2 * x k ≤ 4)).trans h4.le
  refine ⟨bounds, ?_⟩
  intro n hn
  have hb := bounds n hn
  have hx0 : 0 ≤ x n := by linarith [hb.1]
  rw [hr n hn]
  calc x n = Real.sqrt ((x n) ^ 2) := (Real.sqrt_sq hx0).symm
    _ ≤ Real.sqrt (2 * x n) := Real.sqrt_le_sqrt (by nlinarith [hb.2])
