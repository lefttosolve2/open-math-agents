import Mathlib

/-!
# Ample strict transform without regularity of the ambient variety
Source: https://mathoverflow.net/questions/287528
Credit: @asternberg

Suppose I_Z M is generated and O(Y)=M^m ⊗ L, with m>0 and L
ample. Assume the equation is in I_Z^m and its divided equation
on each blow-up chart is regular modulo the exceptional parameter.
This certificate works for singular ambient varieties. On the chart
let t define the exceptional divisor and t^m f be the total equation.
Saturation computes the strict transform. We also give the exact
contact-order test when Z is Cartier in Y.
-/
namespace OMA.S_mo_287528
theorem main :
    (∀ (R : Type) [CommRing R] [IsDomain R] (t f : R) (m : ℕ),
      t ≠ 0 → (∀ y, t ∣ f*y → t ∣ y) →
       ∀ x, ((∃ k : ℕ, t^m*f ∣ t^k*x) ↔ f ∣ x)) ∧
    ∀ (ι : Type) [Fintype ι] (a b : ι → ℕ),
      0 < (∑ i, (a i - min (a i) (b i))) ↔ ∃ i, b i < a i := by
  sorry
end OMA.S_mo_287528
