import OMAStatements.S_mse_1916560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1916560.main := by
  intro A B C D h
  have hD : D = 2 * Real.pi - (A + B + C) := by linarith
  rw [hD, Real.cos_two_pi_sub]
  obtain ⟨p, q, r, hA, hB, hC⟩ : ∃ p q r : ℝ, A = p + q - r ∧ B = p - q + r ∧ C = q + r - p :=
    ⟨(A + B) / 2, (A + C) / 2, (B + C) / 2, by ring, by ring, by ring⟩
  subst hA hB hC
  have e1 : (p + q - r + (p - q + r)) / 2 = p := by ring
  have e2 : (p + q - r + (q + r - p)) / 2 = q := by ring
  have e3 : (p - q + r + (q + r - p)) / 2 = r := by ring
  have e4 : p + q - r + (p - q + r) + (q + r - p) = p + q + r := by ring
  rw [e1, e2, e3, e4]
  simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring
