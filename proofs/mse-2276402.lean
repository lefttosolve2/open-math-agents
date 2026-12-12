import OMAStatements.S_mse_2276402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2276402.main := by
  intro x hx
  have hc : ∀ n, x (n + 1) + x n / 2 = x 1 + x 0 / 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have h2 := hx k
      have e : x (k + 1 + 1) = x (k + 2) := rfl
      rw [e, h2]
      linarith
  have hd : ∀ n, x n - (x 0 + 2 * x 1) / 3 = (x 0 - (x 0 + 2 * x 1) / 3) * (-1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h3 := hc k
      rw [pow_succ, ← mul_assoc, ← ih]
      linarith
  have ht : Filter.Tendsto (fun n : ℕ => (x 0 - (x 0 + 2 * x 1) / 3) * (-1 / 2 : ℝ) ^ n) Filter.atTop
      (nhds ((x 0 - (x 0 + 2 * x 1) / 3) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> norm_num))
  rw [mul_zero] at ht
  have h4 : Filter.Tendsto (fun n => x n - (x 0 + 2 * x 1) / 3) Filter.atTop (nhds 0) :=
    ht.congr (fun n => (hd n).symm)
  have h5 := h4.add_const ((x 0 + 2 * x 1) / 3)
  simpa using h5
