import OMAStatements.S_mse_2041571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2041571.main := by
  intro a b x ha0 ha1 hr
  have h1a : 1 - a ≠ 0 := by linarith
  set L := b / (1 - a) with hL
  have hm : L * (1 - a) = b := by
    rw [hL]
    exact div_mul_cancel₀ b h1a
  have hLfix : a * L + b = L := by linear_combination (-1 : ℝ) * hm
  have key : ∀ n, x n = L + a ^ n * (x 0 - L) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hr, ih, pow_succ]
      linear_combination hLfix
  have hf : x = fun n => L + a ^ n * (x 0 - L) := funext key
  rw [hf]
  have h0 : Filter.Tendsto (fun n : ℕ => a ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1
  have h2 := (h0.mul_const (x 0 - L)).const_add L
  simpa using h2
