import OMAStatements.S_mse_1072742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1072742.main := by
  intro h
  have hroot : (Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 4 : Polynomial (ZMod 7)).IsRoot 2 := by
    simp [Polynomial.IsRoot]
    decide
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root h hroot
  have h3 : (Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 4 : Polynomial (ZMod 7)).degree = 3 := by
    compute_degree!
  rw [h3] at h1
  exact absurd h1 (by decide)
