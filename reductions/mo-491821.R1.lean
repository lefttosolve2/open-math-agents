import OMAStatements.S_mo_491821

-- Reduction mo-491821.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_491821_R1

open OMA.S_mo_491821

def H1 : Prop := ∀ (n : ℕ) (A B : Mat n), skew A → skew B →
    field (anti A) 1 = (2 : ℝ) • A

def H2 : Prop := ∀ (n : ℕ) (A B : Mat n), project (pairBracket (anti A) (anti B)) = 0

def H3 : Prop := ∀ (n : ℕ) (A B : Mat n), tangentProj (field (anti B) (field (anti A) 1)) = 0

def H4 : Prop := ∀ (n : ℕ) (A B : Mat n), ∀ D : Mat n, (skew D ∧
      (∀ C : Mat n, skew C → 2 * metric D C =
        metric (comm A B) C - metric (comm B C) A + metric (comm C A) B)) ↔
      D = (1/2 : ℝ) • comm A B

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_491821.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_491821_R1
