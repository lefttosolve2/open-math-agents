import Mathlib
/-! # Classification of restricted Lie algebras of reductive groups
https://mathoverflow.net/questions/458595

Compare the split multiplicative torus and the norm-one torus of F₃[i]/F₃,
i² = -1. In the regular two-dimensional representation the former acts by
scalars and the latter by complex multiplication of determinant one. At the
identity the differential of the determinant is trace. The restricted power
in these matrix realizations is cubing.
-/
namespace OMA.S_mo_458595
abbrev k := ZMod 3
abbrev M := Matrix (Fin 2) (Fin 2) k
def cm (a b : k) : M := !![a, -b; b, a]
def splitLie : Submodule k M := Submodule.span k {cm 1 0}
def normLie : Submodule k M := (Submodule.span k {cm 1 0, cm 0 1}) ⊓ LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)
def Ordinary (f : splitLie ≃ₗ[k] normLie) : Prop := ∀ x y : splitLie, ∃ z : splitLie, (z : M) = x.val * y.val - y.val * x.val ∧ (f z).val = (f x).val * (f y).val - (f y).val * (f x).val
theorem main : (∃ f : splitLie ≃ₗ[k] normLie, Ordinary f) ∧ ¬ ∃ f : splitLie ≃ₗ[k] normLie, Ordinary f ∧ ∀ x : splitLie, ∃ y : splitLie, y.val = x.val ^ 3 ∧ (f y).val = (f x).val ^ 3 := by sorry
end OMA.S_mo_458595
