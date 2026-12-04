import OMAStatements.S_mo_132869
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  constructor
  · intro hsum
    have hcomp : Summable (fun n : ℕ => (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
      have h1 : 0 < Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hle : Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) ≤ 4 * ((n : ℝ) + 1) := by
        rw [Real.sqrt_le_left (by positivity)]
        rw [mul_pow]; have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
        have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [sq_nonneg (n : ℝ)]
      calc (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) = 1 / (4 * ((n : ℝ) + 1)) := by field_simp
        _ ≤ 1 / Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) := one_div_le_one_div_of_le h1 hle
    have hharm : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
      simpa using hcomp.mul_left 4
    have hharm' : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add, Nat.cast_one] using hharm
    exact Real.not_summable_one_div_natCast hharm'
  · have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simpa using (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hp
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hshift
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + (Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow]
      have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]
    exact one_div_le_one_div_of_le h1 hle
