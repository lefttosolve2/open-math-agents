import Mathlib

/-!
# Rational words and virtual characters

For a word `w` in a free group of rank `n`, the class function
`g ↦ |{(x₁,…,xₙ) ∈ Gⁿ | w(x₁,…,xₙ) = g}|` is a virtual character (a difference of
two characters) of every finite group `G` if and only if the word is rational:
for every finite group `G`, the solution counts of `w = g` and `w = g^e` agree
whenever `e` is coprime to the order of `g`.

Source: https://mathoverflow.net/questions/105854
-- Credit: @max-otc
-/

namespace OMA.S_mo_105854

/-- The number of tuples `x : Fin n → G` evaluating to `g` under the word `w`. -/
def wordCount {n : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (w : FreeGroup (Fin n)) (g : G) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → G => FreeGroup.lift x w = g)).card

/-- A word is rational if its solution counts agree on coprime powers
in every finite group. -/
def IsRationalWord {n : ℕ} (w : FreeGroup (Fin n)) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (g : G) (e : ℤ),
    IsCoprime e (orderOf g : ℤ) →
      wordCount w g = wordCount w (g ^ e)

theorem main :
    ∀ (n : ℕ) (w : FreeGroup (Fin n)),
      IsRationalWord w ↔
        ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
          ∃ (m₁ m₂ : ℕ) (ρ₁ : Representation ℂ G (Fin m₁ → ℂ))
            (ρ₂ : Representation ℂ G (Fin m₂ → ℂ)),
            ∀ g : G, (wordCount w g : ℂ) = ρ₁.character g - ρ₂.character g := by
  sorry

end OMA.S_mo_105854
