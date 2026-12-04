import OMAStatements.S_mo_132869
import Mathlib.Analysis.PSeries

-- Problem: trace-class embeddings
-- Upstream: formal-conjectures statements/mo-132869.lean:0 (declaration OMA.S_mo_132869.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  constructor
  · intro h
    have hShifted : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
        (h.mul_left (1 + Real.pi))
      intro n
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hπ : 0 < Real.pi := Real.pi_pos
      have hProduct : 0 ≤ Real.pi * (n : ℝ) := mul_nonneg hπ.le hn
      have hRoot : Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) ≤
          1 + Real.pi * (n : ℝ) := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨by positivity, by nlinarith⟩
      have hDenom : Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) ≤
          (1 + Real.pi) * ((n : ℝ) + 1) := by
        linarith
      change 1 / ((n : ℝ) + 1) ≤ (1 + Real.pi) *
        (1 / Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2))
      rw [mul_one_div, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
        one_mul, div_le_iff₀ (by positivity)]
      exact hDenom
    have hHarmonic : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 1) :=
      (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one, pow_one] using hShifted)
    have hExponent := Real.summable_one_div_nat_pow.mp hHarmonic
    omega
  · have hSquares : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    apply (summable_nat_add_iff 1).mp
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
      ((summable_nat_add_iff 1).mpr hSquares)
    intro n
    have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hπ : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
    have hMul : ((n + 1 : ℕ) : ℝ) ≤ Real.pi * ((n + 1 : ℕ) : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hn
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ hn hMul 2).trans (by linarith)
