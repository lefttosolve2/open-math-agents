import OMAReductions.R_Erdos734_erdos_734_R2

-- Step Erdos734.erdos_734.R2.H1: count^2 <= C n gives count <= sqrt C * sqrt n <= (sqrt C + 1) sqrt n.
-- Credit: @umutakova7

open Filter Asymptotics

namespace OMA.P_Erdos734_R2_H1

theorem key (C : ℕ) (n c : ℕ) (h : ((c : ℝ)) ^ 2 ≤ (C : ℝ) * n) :
    (c : ℝ) ≤ (Real.sqrt C + 1) * Real.sqrt n := by
  calc (c : ℝ) = Real.sqrt ((c : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt ((C : ℝ) * n) := Real.sqrt_le_sqrt h
    _ = Real.sqrt C * Real.sqrt n := Real.sqrt_mul (Nat.cast_nonneg _) _
    _ ≤ (Real.sqrt C + 1) * Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n : ℝ)]

end OMA.P_Erdos734_R2_H1

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R2.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C + 1, by positivity, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨H, hd, hlt, hc⟩ := hn
  refine ⟨H, hd, hlt, fun t => ?_⟩
  exact OMA.P_Erdos734_R2_H1.key C n _ (by exact_mod_cast hc t)
