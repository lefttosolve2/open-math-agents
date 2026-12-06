import OMAStatements.S_mo_401809

-- Reduction mo-401809.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_401809_R1

open OMA.S_mo_401809

def H1 : Prop := (∀ S : Set ℕ, (∃ f, ProtoPrime S f) ↔
      ∀ B : ℕ, ∃ s ∈ S, 1 < s ∧ B < s.minFac)

def H2 : Prop := ProtoPrime squaresAndSuccessors primeSquare

def H3 : Prop := (∀ p : ℕ, p.Prime → (p ∈ squaresAndSuccessors ↔ ∃ n : ℕ, p = n ^ 2 + 1))

def H4 : Prop := (∀ X : ℕ, countUpTo (Set.range primeSquare) X = X.sqrt.primeCounting) ∧ (∀ᶠ X : ℕ in atTop,
      Real.log 2 * (Real.sqrt X / Real.log X) ≤ (countUpTo (Set.range primeSquare) X : ℝ) ∧
      (countUpTo (Set.range primeSquare) X : ℝ) ≤
        (2 * (Real.log 4 + 1)) * (Real.sqrt X / Real.log X))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_401809.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_401809_R1
