import OMAStatements.S_mse_1978459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1978459.main := by
  intro f h0 h1 hr
  have key : ∀ n, f n = 2 + 3 * (-1 / 3 : ℝ) ^ n ∧ f (n + 1) = 2 + 3 * (-1 / 3 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by norm_num [h0], by norm_num [h1]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 by ring, hr, ih.1, ih.2]
      ring
  have hf : f = fun n => 2 + 3 * (-1 / 3 : ℝ) ^ n := funext fun n => (key n).1
  have habs : |(-1 / 3 : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> norm_num
  refine ⟨2 + 3 * 0, ?_⟩
  rw [hf]
  exact tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul 3)
