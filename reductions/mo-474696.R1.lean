import OMAStatements.S_mo_474696

-- Reduction mo-474696.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_474696_R1

open OMA.S_mo_474696

def H1 : Prop := ∀ (n : ℕ) (p : Fin n → ℝ) (i : Fin n), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
      (p i = 0 → share p i = 0)

def H2 : Prop := ∀ (n : ℕ) (p : Fin n → ℝ) (i : Fin n), (0 < p i → ∃ K : ℕ, 1 ≤ p i * (2:ℝ)^K)

def H3 : Prop := ∀ (n : ℕ) (p : Fin n → ℝ) (i : Fin n), ∀ K : ℕ, 1 ≤ p i * (2:ℝ)^K →
        approximate p i K / 2 ≤ share p i

def H4 : Prop := ∀ (n : ℕ) (p : Fin n → ℝ) (i : Fin n), share p i ≤ (Real.exp 3 + 7) * approximate p i K

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_474696.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_474696_R1
