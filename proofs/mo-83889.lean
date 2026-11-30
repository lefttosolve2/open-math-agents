import OMAStatements.S_mo_83889

-- Problem: Integral involving Laguerre polynomial (MathOverflow 83889)
-- Credit: @yhay81
-- At z = 0 the series is L_0(x) = 1, but (0 - 1)^{-1} exp(0) = -1. (The correct generating
-- function is (1 - z)^{-1} exp(-x z / (1 - z)).)

open OMA.S_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have h0 := h 0 0 (by norm_num)
  have h1 : HasSum (fun n => L n 0 * (0 : ℝ) ^ n) 1 := by
    have : (fun n => L n 0 * (0 : ℝ) ^ n) = fun n => if n = 0 then 1 else 0 := by
      funext n
      rcases n with _ | n
      · simp [L]
      · simp
    rw [this]
    exact hasSum_ite_eq 0 1
  have := h0.unique h1
  norm_num at this
