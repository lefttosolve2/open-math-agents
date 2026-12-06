import OMAStatements.S_mo_454329

-- Reduction mo-454329.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_454329_R1

open OMA.S_mo_454329

def H1 : Prop := (∀ k : Label, ∃ u, admissible k u)

def H2 : Prop := (∀ u, admissible 0 u ↔ ∀ i, (2:ℤ) ∣ u i)

def H3 : Prop := (∀ k l u v, admissible k u → admissible l v →
      admissible (k+l) (composeTranslation k u v) ∧
      act k u ∘ act l v = act (k+l) (composeTranslation k u v))

def H4 : Prop := (∀ k u, admissible k u → admissible k (inverseTranslation k u) ∧
      act k u ∘ act k (inverseTranslation k u) = id ∧
      act k (inverseTranslation k u) ∘ act k u = id) ∧ ∀ (k : Label) (u : Point), admissible k u → (k ≠ 0 ∨ u ≠ 0) →
      ∀ n : ℕ, 0 < n → (act k u)^[n] (0:Point) ≠ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_454329.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_454329_R1
