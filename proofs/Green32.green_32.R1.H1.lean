import OMAReductions.R_Green32_green_32_R1
import Mathlib

-- Step Green32.green_32.R1.H1: hypothesis H1 of reduction Green32.green_32.R1
-- Bridge: for p > 10000, floor (sqrt p) = Nat.sqrt p, floor (100 p / sqrt p) = Nat.sqrt (10000 p),
-- and 100 < sqrt p < p.
-- Credit: @ryanchard

open Filter

theorem OMA.solution : OMA.R_Green32_green_32_R1.H1 := by
  intro h
  unfold Green32.HasLargeGapDilate
  filter_upwards [h, eventually_ge_atTop 10001] with p hp hp1 hpr
  have hpR : (10001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hpos : (0 : ℝ) < (p : ℝ) := by linarith
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hpos.le
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith
  · intro A hA
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at hA
    obtain ⟨c, hc⟩ := hp hpr A hA
    refine ⟨c, ?_⟩
    have e : 100 * (p : ℝ) / Real.sqrt p = Real.sqrt ((10000 * p : ℕ) : ℝ) := by
      rw [div_eq_iff hs.ne']
      push_cast
      rw [Real.sqrt_mul (by norm_num), show (10000 : ℝ) = 100 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      nlinarith
    rw [e, Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact hc
