import FormalConjectures.OEIS.«212334»

/-!
# OeisA212334.conjecture_2: split off the smallest cases

H1 is the case r = 2 with p ≤ 13 (p = 5, 7, 11, 13), a finite computation.
H2 is the open remainder: r ≥ 3, or r = 2 with p > 13.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA212334_conjecture_2_R1

/-- The finite cases r = 2, p ≤ 13. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 13 →
    OeisA212334.a (p ^ 2) % (p ^ (3 * 2 + 3)) = OeisA212334.a (p ^ (2 - 1)) % (p ^ (3 * 2 + 3))

/-- The open remainder. -/
def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → (r = 2 → 13 < p) →
    OeisA212334.a (p ^ r) % (p ^ (3 * r + 3)) = OeisA212334.a (p ^ (r - 1)) % (p ^ (3 * r + 3))

theorem main : H1 → H2 → type_of% @OeisA212334.conjecture_2 := by
  intro h1 h2 p r hp hp5 hr2
  by_cases hc : r = 2 ∧ p ≤ 13
  · obtain ⟨rfl, hp13⟩ := hc
    exact h1 p hp hp5 hp13
  · exact h2 p r hp hp5 hr2 (fun h => by omega)

end OMA.R_OeisA212334_conjecture_2_R1
