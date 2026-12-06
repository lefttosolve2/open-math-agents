import OMAStatements.S_mo_223775

-- Reduction mo-223775.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_223775_R1

open OMA.S_mo_223775

def H1 : Prop := (∀ A B C D : Fin 3 → ℝ, len (B - A) + len (C - B) + len (D - C) = 1 →
      |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 ≤ 1 / 162)

def H2 : Prop := (∃ A B C D : Fin 3 → ℝ, len (B - A) + len (C - B) + len (D - C) = 1 ∧
      |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 = 1 / 162)

def H3 : Prop := (∀ O A B C : Fin 3 → ℝ, len (A - O) + len (B - O) + len (C - O) = 1 →
      |Matrix.det (Matrix.of ![A - O, B - O, C - O])| / 6 ≤ 1 / 162)

def H4 : Prop := (∃ O A B C : Fin 3 → ℝ, len (A - O) + len (B - O) + len (C - O) = 1 ∧
      |Matrix.det (Matrix.of ![A - O, B - O, C - O])| / 6 = 1 / 162)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_223775.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_223775_R1
