import OMAReductions.R_mo_294527_R2

-- Step mo-294527.R2.H1: hypothesis H1 of reduction mo-294527.R2
-- Credit: @xiehaifeng717-ui
-- H1 := ∀ n : ℕ, 1 ≤ n → concatenation n % 7 = 6 → concatenation n ≤ 10^28 →     ¬ (concatenation n).Prime

theorem OMA.solution : OMA.R_mo_294527_R2.H1 :=
  OMA.R_mo_294527_R2.small_values

