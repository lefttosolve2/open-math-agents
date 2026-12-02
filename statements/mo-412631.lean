import Mathlib

/-!
# Non-emptiness of spectrum $\sigma(a)$ in non-Archimedean Banach algebras

Source: https://mathoverflow.net/questions/412631
Credit: @marcusbuffett

In a field extension the spectrum over the base field is empty precisely
when the element lies outside the image of the base field. In particular,
for every prime p, a square root of p in the completed algebraic closure
of the p-adics has empty spectrum over the p-adics.
-/

namespace OMA.S_mo_412631

theorem main :
    (∀ (K E : Type) [Field K] [Field E] [Algebra K E] (a : E),
      spectrum K a = ∅ ↔ a ∉ Set.range (algebraMap K E)) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ a : ℂ_[p],
      a ^ 2 = algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p]) ∧ spectrum ℚ_[p] a = ∅ := by
  sorry

end OMA.S_mo_412631
