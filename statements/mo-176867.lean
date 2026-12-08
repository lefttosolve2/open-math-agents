import Mathlib

/-!
# Commutant of a tensor product versus tensor product of commutants
Source: https://mathoverflow.net/questions/176867
For a commutative ring `R`, free finite `R`-modules `V`, `W`, finite sets `X ⊆ End V`, `Y ⊆ End W`, the
asker considers the canonical map `C_X ⊗ C_Y → C_{X ⊠ Y}` (commutants of `X`, `Y` and of
`{x ⊗ 1} ∪ {1 ⊗ y}` in `End (V ⊗ W)`) and asks under which conditions on `R` it is always an isomorphism
(they know it is for Dedekind domains). Claim: this condition is not automatic for a noetherian ring;
for the (noetherian, non-reduced) ring `R = ZMod 4`, with `V = W = R^2`, there are single endomorphisms
`x`, `y` such that the canonical map is not surjective: some endomorphism of `V ⊗ W` commuting with
`x ⊗ 1` and `1 ⊗ y` is not in the image of `C_X ⊗ C_Y`.
-/

namespace OMA.S_mo_176867

open TensorProduct

/-- The canonical map `C_X ⊗ C_Y → End (V ⊗ W)` sending `f ⊗ g` to `f ⊗ g`. -/
noncomputable def canon {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (X : Set (Module.End R V)) (Y : Set (Module.End R W)) :
    (Subalgebra.centralizer R X) ⊗[R] (Subalgebra.centralizer R Y) →ₗ[R] Module.End R (V ⊗[R] W) :=
  (TensorProduct.homTensorHomMap (RingHom.id R) V W V W) ∘ₗ
    TensorProduct.map (Subalgebra.centralizer R X).val.toLinearMap
      (Subalgebra.centralizer R Y).val.toLinearMap

/-- The set `X ⊠ Y = {x ⊗ 1} ∪ {1 ⊗ y}` of endomorphisms of `V ⊗ W`. -/
def boxSet {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (X : Set (Module.End R V)) (Y : Set (Module.End R W)) :
    Set (Module.End R (V ⊗[R] W)) :=
  (fun x => LinearMap.rTensor W x) '' X ∪ (fun y => LinearMap.lTensor V y) '' Y

theorem main : ∃ (X : Finset (Module.End (ZMod 4) (Fin 2 → ZMod 4)))
    (Y : Finset (Module.End (ZMod 4) (Fin 2 → ZMod 4))),
    ∃ T ∈ Subalgebra.centralizer (ZMod 4) (boxSet (R := ZMod 4) (V := Fin 2 → ZMod 4) (W := Fin 2 → ZMod 4) (X : Set _) (Y : Set _)),
      T ∉ (canon (V := Fin 2 → ZMod 4) (W := Fin 2 → ZMod 4) (X : Set _) (Y : Set _)).range := by
  sorry

end OMA.S_mo_176867
