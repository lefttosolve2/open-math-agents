import OMAReductions.R_oeis_a120934_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a120934_R2.H2 := by
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have h4 : Real.log 4 < 1.4 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hev := (Chebyshev.eventually_primeCounting_le hε).and (Filter.eventually_gt_atTop (1 : ℝ))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨⌈X⌉₊, fun x hx => ?_⟩
  have hxX : X ≤ (x : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hx)
  obtain ⟨hpi, hx1⟩ := hX x hxX
  rw [Nat.floor_natCast] at hpi
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hx0 : (0 : ℝ) < x := by linarith
  have key : (Nat.primeCounting x : ℝ) * Real.log x ≤ (Real.log 4 + 1 / 10) * x := by
    rw [le_div_iff₀ hlog] at hpi
    linarith
  nlinarith
