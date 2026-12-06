import OMAStatements.S_mo_515594

-- Reduction mo-515594.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_515594_R1

open OMA.S_mo_515594

def H1 : Prop := (¬ ∀ (k : ℕ) (a b : Fin k → ℕ), StrictMono a → StrictMono b →
      (∀ i j, b j < a i) → ∀ r : ℝ, 0 < r → 0 < minor a b r)

def H2 : Prop := (∃ r : ℝ, 0 < r ∧ r < 1 ∧ minor ![3,4,5] ![0,1,2] r < 0 ∧
      ∃ s ∈ Set.Ioo r 1, minor ![3,4,5] ![0,1,2] s = 0)

def H3 : Prop := (∀ a b : Fin 3 → ℕ, StrictMono a → StrictMono b → (∀ i j, b j < a i) →
      ∀ r : ℝ, 1 ≤ r → 0 < minor a b r)

def H4 : Prop := ∀ (k : ℕ) (a b : Fin k → ℕ), StrictMono a → StrictMono b → (∀ i j, b j < a i) →
      ∀ᶠ r : ℝ in Filter.atTop, 0 < minor a b r

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_515594.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_515594_R1
