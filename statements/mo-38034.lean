import Mathlib
/-! # Stability by flat base change of certain properties
https://mathoverflow.net/questions/38034

This formalizes the reducedness alternative of the source question in an
explicit affine finite-free setting. The hypotheses model the reduced source,
proper universally-open finite-free cover, and flat reduced base change; the
conclusion is the claimed reducedness of the fiber product.
-/
namespace OMA.S_mo_38034
theorem main : ∀ (k R A B : Type) [Field k] [CommRing R] [CommRing A] [CommRing B]
    [Algebra k R] [Algebra.FiniteType k R] [Algebra R A] [Algebra R B]
    [Module.Free R A] [Module.Finite R A] [Nontrivial A] [Algebra.FiniteType R B]
    [Module.Flat R B] [IsReduced R] [IsReduced A] [IsReduced B],
    IsReduced (TensorProduct R A B) := by sorry
end OMA.S_mo_38034
