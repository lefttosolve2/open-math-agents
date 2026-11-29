import Mathlib

open MeasureTheory

namespace OMA.S_mo_208488

/-- For a bounded function on a bounded subset of Euclidean space,
use the Lebesgue criterion for its zero extension in an enclosing
rectangle: Riemann integrability means continuity almost everywhere.
The criterion is unchanged by extending to the full ambient space. -/
def riemannOn {n : ℕ} (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  BddAbove (Set.range fun x => |D.indicator f x|) ∧
    ∀ᵐ x ∂volume, ContinuousAt (D.indicator f) x

/-- If the two zero extensions are Riemann integrable, the zero extension
from the union is Riemann integrable, with no boundary hypothesis. -/
theorem main : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (D₁ D₂ : Set (Fin n → ℝ)),
    Bornology.IsBounded D₁ → Bornology.IsBounded D₂ →
    riemannOn f D₁ → riemannOn f D₂ → riemannOn f (D₁ ∪ D₂) := by
  sorry

end OMA.S_mo_208488
