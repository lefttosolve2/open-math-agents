import OMAStatements.S_mse_1570180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1570180.main := by
  intro a ha
  have hn : ‖a‖ < 1 := by simpa using ha
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_abs_lt_one ha
  have h3 := h1.add h2
  have h4 : (fun n : ℕ => (n : ℝ) * a ^ n + a ^ n) = fun n : ℕ => ((n + 1 : ℕ) : ℝ) * a ^ n := by
    funext n
    push_cast
    ring
  rw [h4] at h3
  rw [h3.tsum_eq]
  have h5 : (1 - a) ≠ 0 := by
    have := (abs_lt.mp ha).2
    linarith
  field_simp
  ring
