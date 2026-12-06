import OMAStatements.S_mo_252483
import Mathlib

/-!
# Proof of mo-252483: Strict diagonal heat kernel bound on the flat circle

For any `t > 0` and any real velocity profile `v`, the Gaussian integral factor
`exp (-(∫ s in 0..t, (v s)^2) / 4)` is at most `1`, whereas the diagonal theta sum
`∑' k : ℤ, exp (-k^2 / (4 * t))` is strictly greater than `1` because every term is positive and
the `k = 0` and `k = 1` terms contribute `1 + exp (-1 / (4 * t)) > 1`.
-/

namespace OMA.P_mo_252483

open OMA.S_mo_252483 MeasureTheory

theorem main_proof : type_of% @OMA.S_mo_252483.main := by
  intro t ht v
  let f : ℤ → ℝ := fun k => Real.exp (-((k : ℝ) ^ 2) / (4 * t))
  have hf_pos : ∀ k : ℤ, 0 < f k := fun k => Real.exp_pos _
  let r : ℝ := Real.exp (-1 / (4 * t))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hnat_sum : Summable (fun n : ℕ => f n) := by
    refine Summable.of_nonneg_of_le (fun n => (hf_pos n).le) (fun n => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    dsimp [f, r]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by norm_num) n
    have h4t : 0 < 4 * t := by positivity
    calc -((n : ℝ) ^ 2) / (4 * t)
        ≤ -(n : ℝ) / (4 * t) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right hn_le h4t.le
      _ = (n : ℝ) * (-1 / (4 * t)) := by ring
  have hneg_sum : Summable (fun n : ℕ => f (-n)) := by
    convert hnat_sum using 1
    ext n
    simp [f]
  have hsumm : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hnat_sum, hneg_sum⟩
  have hsum_ge : f 0 + f 1 ≤ ∑' k : ℤ, f k := by
    have hle := hsumm.sum_le_tsum ({0, 1} : Finset ℤ) fun k _ => (hf_pos k).le
    simpa [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)] using hle
  have hf0 : f 0 = 1 := by simp [f]
  have htsum_gt : 1 < ∑' k : ℤ, f k := by
    have hf1_pos : 0 < f 1 := hf_pos 1
    linarith
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (v s) ^ 2 := by
    by_cases hi : IntervalIntegrable (fun s => (v s) ^ 2) volume 0 t
    · exact intervalIntegral.integral_nonneg ht.le fun _ _ => sq_nonneg _
    · rw [intervalIntegral.integral_undef hi]
  have hexp_le : Real.exp (-(∫ s in (0 : ℝ)..t, (v s) ^ 2) / 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hpref_pos : 0 < 1 / Real.sqrt (4 * Real.pi * t) := by positivity
  calc (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(∫ s in (0 : ℝ)..t, (v s) ^ 2) / 4)
      ≤ (1 / Real.sqrt (4 * Real.pi * t)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hpref_pos.le
    _ < (1 / Real.sqrt (4 * Real.pi * t)) * ∑' k : ℤ, f k :=
        mul_lt_mul_of_pos_left htsum_gt hpref_pos
    _ = circleDiagonal t := rfl

end OMA.P_mo_252483

theorem OMA.solution : type_of% @OMA.S_mo_252483.main := OMA.P_mo_252483.main_proof
