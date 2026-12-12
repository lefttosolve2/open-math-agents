import OMAStatements.S_mse_1474912
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1474912.main := by
  intro n a b hb
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => a k * Real.sqrt (b k))
    (fun k => Real.sqrt (b k))
  have e1 : ∀ k, a k * Real.sqrt (b k) * Real.sqrt (b k) = a k * b k := fun k => by
    rw [mul_assoc, Real.mul_self_sqrt (hb k)]
  have e2 : ∀ k, (a k * Real.sqrt (b k)) ^ 2 = b k * a k ^ 2 := fun k => by
    rw [mul_pow, Real.sq_sqrt (hb k)]
    ring
  have e3 : ∀ k, Real.sqrt (b k) ^ 2 = b k := fun k => Real.sq_sqrt (hb k)
  simp only [e1, e2, e3] at h
  exact h
