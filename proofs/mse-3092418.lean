import OMAStatements.S_mse_3092418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3092418.main := by
  intro G _ a b
  have e : a⁻¹ * b⁻¹ = (b * a)⁻¹ := by rw [mul_inv_rev]
  have hc : ∀ n : ℕ, (b * a) ^ n = a⁻¹ * (a * b) ^ n * a := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      group
  rw [e, orderOf_inv, orderOf_eq_orderOf_iff]
  intro n
  rw [hc n]
  constructor
  · intro h
    rw [h]
    group
  · intro h
    calc (a * b) ^ n = a * (a⁻¹ * (a * b) ^ n * a) * a⁻¹ := by group
      _ = 1 := by rw [h]; group
