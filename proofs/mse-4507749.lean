import OMAStatements.S_mse_4507749
import Mathlib

open scoped ENNReal BigOperators
open OMA.S_mse_4507749

lemma hs (n : ℕ) : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ (n + 2)) := by
  have h := (Real.summable_one_div_nat_pow (p := n + 2)).2 (by omega)
  simpa [one_div, add_comm] using (summable_nat_add_iff 1).2 h

lemma hterm (n : ℕ) :
    ENNReal.ofReal (zeta (n+2) / (Nat.factorial (n+2) : ℝ)) =
      ∑' k : ℕ, ENNReal.ofReal ((1 : ℝ) / ((k : ℝ)+1)^(n+2) /
        (Nat.factorial (n+2) : ℝ)) := by
  rw [show zeta (n+2) = ∑' k : ℕ, (1 : ℝ) / ((k : ℝ)+1)^(n+2) by rfl]
  rw [div_eq_mul_inv, ENNReal.ofReal_mul]
  · rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hs n)]
    rw [← ENNReal.tsum_mul_right]
    apply congrArg (fun x : ENNReal => x)
    congr 1
    funext k
    rw [← ENNReal.ofReal_mul]
    · congr 1

    · positivity
  · positivity

 theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  simp_rw [hterm]
  rw [ENNReal.tsum_comm]
  congr 1
  funext k
  let x : ℝ := 1 / ((k : ℝ) + 1)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have ht := (summable_nat_add_iff 2).2 h.summable
  have he := h.summable.sum_add_tsum_nat_add 2
  rw [h.tsum_eq] at he
  simp [Finset.sum_range_succ] at he
  change _ = ENNReal.ofReal (Real.exp x - 1 - x)
  have hh : Real.exp x - 1 - x = ∑' n : ℕ, x ^ (n+2) / ((n+2).factorial : ℝ) := by linarith
  rw [hh, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ht]
  simp [x, one_div, inv_pow]
