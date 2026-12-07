import OMAStatements.S_mo_352044

-- Reduction mo-352044.R2: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_352044_R2

open OMA.S_mo_352044

def H1 : Prop := ∀ n : ℕ, 0<n →
    (∀ (T : Tiles ℝ n) (g : Diagram n) (x y : Gap n → ℝ), Fits T g x y →
      rim T g = 2*((∑ j, x j)+(∑ j, y j)))

def H2 : Prop := ∀ n : ℕ, (∃ I : Tiles ℕ n, Positive (integerTiles I) ∧
      (perimeters (integerTiles I)).card = program n ∧
      ∀ T : Tiles ℝ n, Positive T → (perimeters T).card ≤ (perimeters (integerTiles I)).card)

def H3 : Prop := ∀ n : ℕ, program n ≤ 4^n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_352044.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_352044_R2
