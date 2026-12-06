import OMAStatements.S_mo_460581
import Mathlib

/-!
P is the orthogonal projection onto the unit vector (a, b): it is symmetric, P * P = P (each entry
reduces to a^2 + b^2 = 1), so P^3 - P = 0, and the quadratic form equals (a v0 + b v1)^2 ≥ 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h P
  have hPP : P * P = P := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp [P]
      linear_combination a ^ 2 * h
    · simp [P]
      linear_combination (a * b) * h
    · simp [P]
      linear_combination (a * b) * h
    · simp [P]
      linear_combination b ^ 2 * h
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [hPP, hPP, sub_self]
  · intro v
    have hq : ∑ i, ∑ j, v i * P i j * v j = (a * v 0 + b * v 1) ^ 2 := by
      simp [Fin.sum_univ_two, P]
      ring
    rw [hq]
    positivity
