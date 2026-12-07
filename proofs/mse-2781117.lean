import OMAStatements.S_mse_2781117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2781117.main := by
  intro F _
  refine ⟨-1, 0, ?_⟩
  have h1 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F) ∣ Polynomial.X ^ 3 - 1 :=
    ⟨Polynomial.X - 1, by ring⟩
  have h2 : (Polynomial.X ^ 3 - 1 : Polynomial F) ∣ (Polynomial.X ^ 3) ^ 14 - 1 ^ 14 :=
    sub_dvd_pow_sub_pow _ _ 14
  have h3 := (h1.trans h2).mul_left Polynomial.X
  have e : Polynomial.X ^ 43 + Polynomial.C (-1 : F) * Polynomial.X + Polynomial.C 0 = Polynomial.X * ((Polynomial.X ^ 3) ^ 14 - 1 ^ 14) := by
    simp only [map_neg, map_one, map_zero]
    ring
  rw [e]
  exact h3
