import OMAStatements.S_mse_329526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_329526.main := by
  intro x
  have e : Real.cos x ^ 2 - Real.sin x ^ 2 = Real.cos (2 * x) := by
    rw [Real.cos_two_mul, Real.sin_sq]
    ring
  rw [e, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; ring⟩
