import OMAReductions.R_Erdos68_erdos_68_R1_H1_R1

-- Step Erdos68.erdos_68.R1.H1.R1.H1: for n ≥ 1,
--   1 / ((n+2)! - 1) < 1/(n+1)! - 1/(n+2)! = (n+1) / (n+2)!,
-- which after clearing denominators is n + 1 < n (n+2)!.

theorem OMA.solution : OMA.R_Erdos68_erdos_68_R1_H1_R1.H1 := by
  show ∀ n : ℕ, 1 ≤ n → (((1 / (((n + 2).factorial : ℚ) - 1) : ℚ)) : ℝ) <
      1 / ((n + 1).factorial : ℝ) - 1 / ((n + 1 + 1).factorial : ℝ)
  intro n hn
  push_cast
  set F : ℝ := ((n + 1).factorial : ℝ) with hF
  have hfac : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * F := by
    rw [hF, show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ]
    push_cast
    ring
  have hF2 : (2 : ℝ) ≤ F := by
    have h : 2 ≤ (n + 1).factorial := by
      calc 2 = (1 + 1).factorial := by decide
        _ ≤ (n + 1).factorial := Nat.factorial_le (by omega)
    rw [hF]
    exact_mod_cast h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show n + 1 + 1 = n + 2 by ring, hfac]
  have hpos1 : 0 < ((n : ℝ) + 2) * F - 1 := by nlinarith
  have hpos2 : 0 < ((n : ℝ) + 2) * F := by positivity
  have hrhs : 1 / F - 1 / (((n : ℝ) + 2) * F) = ((n : ℝ) + 1) / (((n : ℝ) + 2) * F) := by
    field_simp
    ring
  rw [hrhs, div_lt_div_iff₀ hpos1 hpos2]
  nlinarith
