import Mathlib

/-!
# The product IJ of ideals is an ideal contained in I ∩ J

The question asks whether the product `IJ` of ideals `I, J` of a ring `A` is an ideal, and for a proof that `IJ ⊆ I ∩ J`.
Formalized here: for ideals `I J` of a commutative ring `A`, the ideal product satisfies `I * J ≤ I ⊓ J`.

Source: https://math.stackexchange.com/questions/2919382
-/

namespace OMA.S_mse_2919382

theorem main : ∀ (A : Type) [CommRing A] (I J : Ideal A), I * J ≤ I ⊓ J := by
  sorry

end OMA.S_mse_2919382
