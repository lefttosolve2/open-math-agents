import OMAReductions.R_mo_446494_R3

-- Step mo-446494.R3.H1: hypothesis H1 of reduction mo-446494.R3
-- Credit: @markgoho
-- H1 := ∀ (d : ℕ) (p : ℤ), p ≠ 0 → ∀ f : ℚ[X], f.natDegree ≤ d →   (∀ z : ℤ, ∃ a : ℤ, f.eval (z : ℚ) = (a : ℚ)) →   ∀ z : ℤ, ∃ a : ℤ, (p : ℚ)^(d*d) * f.eval ((z : ℚ)/(p : ℚ)) = (a : ℚ)

theorem OMA.solution : OMA.R_mo_446494_R3.H1 := by
  exact OMA.R_mo_446494_R3.clear_dilation
