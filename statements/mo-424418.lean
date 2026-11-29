import Mathlib

namespace OMA.S_mo_424418

abbrev Closure := AlgebraicClosure (ZMod 2)

def HasPeriod (s : ℤ → ZMod 2) (t : ℕ) : Prop :=
  0 < t ∧ ∀ j : ℤ, s j = s (j + t)

abbrev PeriodicSequence := {s : ℤ → ZMod 2 // ∃ t : ℕ, HasPeriod s t}

/-- The existence question for a Frobenius-compatible additive coding. -/
theorem main : ∃ f : Closure ≃ PeriodicSequence,
    (∀ (x y : Closure) (j : ℤ), (f (x + y)).val j = (f x).val j + (f y).val j) ∧
    (∀ x : Closure, x ≠ 0 →
      IsLeast {t : ℕ | HasPeriod (f x).val t} (minpoly (ZMod 2) x).natDegree) ∧
    (∀ x y : Closure, minpoly (ZMod 2) x = minpoly (ZMod 2) y →
      ∃ t : ℤ, ∀ j : ℤ, (f x).val j = (f y).val (j + t)) ∧
    (∀ (x : Closure) (j : ℤ), (f (x ^ 2)).val (j + 1) = (f x).val j) := by
  sorry

end OMA.S_mo_424418
