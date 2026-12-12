import OMAReductions.R_mo_277969_R1
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Comparison test: (k+2)! <= 2 (k+2)^k by induction, so m!/m^m <= 2/m^2 for every m >= 1,
-- and the series is dominated by 2 * sum 1/(n+1)^2, which converges.

namespace OMA.R_mo_277969_R1_Proof
open OMA.S_mo_277969

theorem fact_le (k : ℕ) : (k + 2).factorial ≤ 2 * (k + 2) ^ k := by
  induction k with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ]
    have h1 : (k + 2) ^ k ≤ (k + 2 + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    calc (k + 2 + 1) * (k + 2).factorial ≤ (k + 2 + 1) * (2 * (k + 2) ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 2 + 1) * (2 * (k + 2 + 1) ^ k) := by gcongr
      _ = 2 * (k + 2 + 1) ^ (k + 1) := by ring

theorem nat_bound (n : ℕ) : (n + 1).factorial * (n + 1) ^ 2 ≤ 2 * (n + 1) ^ (n + 1) := by
  rcases n with _ | k
  · simp
  · have := fact_le k
    calc (k + 1 + 1).factorial * (k + 1 + 1) ^ 2 ≤ 2 * (k + 2) ^ k * (k + 2) ^ 2 := by
          rw [show k + 1 + 1 = k + 2 by ring]; exact Nat.mul_le_mul_right _ this
      _ = 2 * (k + 1 + 1) ^ (k + 1 + 1) := by ring

theorem term_le (n : ℕ) : term n ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
  unfold term
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h := nat_bound n
  have h' : ((n + 1).factorial : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ 2 * ((n : ℝ) + 1) ^ (n + 1) := by
    exact_mod_cast h
  field_simp
  nlinarith [h', pow_pos hpos 2, pow_pos hpos (n+1)]

theorem summ : Summable term := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => ?_) term_le (hs.mul_left 2)
  unfold term; positivity

end OMA.R_mo_277969_R1_Proof

theorem OMA.solution : OMA.R_mo_277969_R1.H1 := by
  unfold OMA.R_mo_277969_R1.H1
  exact OMA.R_mo_277969_R1_Proof.summ
