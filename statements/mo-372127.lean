import Mathlib

/-!
# How can we interpret Groebner basis in a special case?

Source: https://mathoverflow.net/questions/372127
Credit: @marcusbuffett

A Gröbner–Shirshov completion over the rationals can introduce a relation
of degree one. In the free Lie algebra on x and y, start with [y,x]−x
and [y,x]−y. In degree-lexicographic order with y>x the common leading
word is yx, and their inclusion composition is y−x.
-/

namespace OMA.S_mo_372127

abbrev FreeLie := FreeLieAlgebra ℚ Bool
abbrev WordAlgebra := MonoidAlgebra ℚ (FreeMonoid Bool)
noncomputable local instance : LieRing WordAlgebra := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℚ WordAlgebra := LieAlgebra.ofAssociativeAlgebra

noncomputable def letter (x : Bool) : FreeLie := FreeLieAlgebra.of ℚ x

noncomputable def expand : FreeLie →ₗ⁅ℚ⁆ WordAlgebra :=
  FreeLieAlgebra.lift ℚ (fun x => MonoidAlgebra.of ℚ _ (FreeMonoid.of x))

def word (xs : List Bool) : FreeMonoid Bool := FreeMonoid.ofList xs

noncomputable def relation₁ : FreeLie := ⁅letter true, letter false⁆ - letter false
noncomputable def relation₂ : FreeLie := ⁅letter true, letter false⁆ - letter true

/-- Exact degree, read in the associative word expansion. -/
def HasDegree (r : FreeLie) (d : ℕ) : Prop :=
  (∀ w : FreeMonoid Bool, d < w.length → (expand r).coeff w = 0) ∧
  (∃ w : FreeMonoid Bool, w.length = d ∧ (expand r).coeff w ≠ 0)

theorem main :
  HasDegree relation₁ 2 ∧ HasDegree relation₂ 2 ∧
    (expand relation₁).coeff (word [true, false]) = 1 ∧
    (expand relation₂).coeff (word [true, false]) = 1 ∧
    (relation₁ - relation₂ = letter true - letter false) ∧ HasDegree (relation₁ - relation₂) 1 := by
  sorry

end OMA.S_mo_372127
