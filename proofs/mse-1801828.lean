import OMAStatements.S_mse_1801828
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1801828.main := by
  intro b L hL hb hs
  have hev : ∀ᶠ n in Filter.atTop, L / 2 < b n := hb.eventually (lt_mem_nhds (by linarith))
  have h2 : Summable (fun n : ℕ => L / 2 * (1 / (n : ℝ))) := by
    refine Summable.of_norm_bounded_eventually_nat hs ?_
    filter_upwards [hev] with n hn
    have hnn : 0 ≤ L / 2 * (1 / (n : ℝ)) := mul_nonneg (by linarith) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_one_div]
    exact div_le_div_of_nonneg_right hn.le (Nat.cast_nonneg n)
  have h3 : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
    refine (h2.mul_left (2 / L)).congr fun n => ?_
    rw [← mul_assoc, div_mul_div_comm, mul_comm 2 L, div_self (mul_pos hL two_pos).ne', one_mul]
  exact Real.not_summable_one_div_natCast h3
