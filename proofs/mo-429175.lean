import OMAStatements.S_mo_429175
import Mathlib

/-!
Take x = e_0 (first basis vector). The double sum is then u * A 0 0 - v * B 0 0.
If B 0 0 = 0 take (u, v) = (0, 1); otherwise take (u, v) = (B 0 0, A 0 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  have h0 : (Pi.single 0 1 : Fin 3 → ℚ) 0 = 1 := Pi.single_eq_same _ _
  have h1 : (Pi.single 0 1 : Fin 3 → ℚ) 1 = 0 := by simp
  have h2 : (Pi.single 0 1 : Fin 3 → ℚ) 2 = 0 := by simp
  have hx : (Pi.single 0 1 : Fin 3 → ℚ) ≠ 0 := by
    intro h
    have := congr_fun h 0
    rw [h0] at this
    exact one_ne_zero this
  by_cases hB : B 0 0 = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, Pi.single 0 1, hx, ?_⟩
    have hB' : ((B 0 0 : ℤ) : ℚ) = 0 := by simp [hB]
    simp only [Fin.sum_univ_three]
    rw [h0, h1, h2]
    linear_combination -hB'
  · refine ⟨B 0 0, A 0 0, Or.inl hB, Pi.single 0 1, hx, ?_⟩
    simp only [Fin.sum_univ_three]
    rw [h0, h1, h2]
    ring
