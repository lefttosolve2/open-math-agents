import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1
import Mathlib

/-! Monotonicity of prefix sums and a factor-two bound for dyadic rounding. -/

open Filter Finset Asymptotics

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H1 := by
  intro a C J hj
  apply IsBigO.of_bound (2 * (C : ℝ))
  filter_upwards [eventually_ge_atTop (2 ^ J : ℕ)] with x hx
  let j := Nat.log 2 x
  have hx0 : x ≠ 0 := by
    have hp : 0 < (2 : ℕ)^J := by positivity
    omega
  have hJ : J ≤ j := (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) hx0).mpr hx
  have hupper : x ≤ 2 ^ (j + 1) := (Nat.lt_pow_succ_log_self (by decide) x).le
  have hlower : 2 ^ j ≤ x := Nat.pow_log_le_self 2 hx0
  have hs : (∑ n ∈ range (x + 1), a n) ≤ ∑ n ∈ range (2 ^ (j + 1) + 1), a n :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hupper)) (by intros; positivity)
  have hcap : (∑ n ∈ range (x + 1), a n) ≤ (2 * C) * x := by
    refine hs.trans ((hj (j + 1) (by omega)).trans ?_)
    rw [pow_succ]
    calc
      C * ((2 : ℕ) ^ j * 2) = (2 * C) * 2 ^ j := by ring
      _ ≤ (2 * C) * x := Nat.mul_le_mul_left _ hlower
  have hR : (∑ n ∈ range (x + 1), (a n : ℝ)) ≤ (2 * (C : ℝ)) * (x : ℝ) := by exact_mod_cast hcap
  have hs0 : (0 : ℝ) ≤ ∑ n ∈ range (x + 1), (a n : ℝ) :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hxR : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  simpa only [Real.norm_eq_abs, abs_of_nonneg hs0, abs_of_nonneg hxR] using hR
