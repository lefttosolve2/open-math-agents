import Mathlib

/-!
# Induced G-action on the Cartier dual of a formal group scheme

Source https://mathoverflow.net/questions/486692

Let D be the commutative distribution Hopf algebra of the formal group.
Its continuous coordinate algebra is the linear dual of D, with the finite
topology. Over a test algebra B the distribution coalgebra is B ⊗ D.
Continuous pullback on coordinates is precomposition with the corresponding
coalgebra map on distributions. Compatibility with the group operation is
expressed by evaluating the completed comultiplication on pairs of
distributions. No finite-dimensionality assumption on D is needed.

The coordinate pullback of the action is the pullback at the universal
R-point of G. Its values are R-linear on R ⊗ D, the tensor description of
R-valued continuous coordinates. Since R is finite-dimensional, these
forms identify with R ⊗ A for A the coordinate algebra. Pairing with
linear forms on R and D specifies the transpose of the pullback.

A point of the Cartier dual is an algebra map D → B, equivalently a
B-algebra map B ⊗ D → B. The group operation on these maps is convolution.
Evaluating the point on a group-like distribution gives the corresponding
character value, so the pointwise identity below is precomposition by the
original action.
-/

namespace OMA.S_mo_486692

open scoped TensorProduct
open WithConv

abbrev Point (k A B : Type) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] := WithConv (A →ₐ[k] B)

/-- Distribution maps of a left action by formal group homomorphisms. -/
structure LeftAction (k R D : Type) [Field k] [CommRing R] [CommRing D]
    [HopfAlgebra k R] [HopfAlgebra k D] where
  push : ∀ (B : Type) [CommRing B] [Algebra k B], Point k R B →
    B ⊗[k] D →ₗc[B] B ⊗[k] D
  counit_pullback : ∀ (B : Type) [CommRing B] [Algebra k B] (g : Point k R B)
    (φ : Module.Dual B (B ⊗[k] D)), φ (push B g 1) = φ 1
  comul_pullback : ∀ (B : Type) [CommRing B] [Algebra k B] (g : Point k R B)
    (φ : Module.Dual B (B ⊗[k] D)) (x y : B ⊗[k] D),
    φ (push B g (x * y)) = φ (push B g x * push B g y)
  one_apply : ∀ (B : Type) [CommRing B] [Algebra k B] (x : B ⊗[k] D), push B 1 x = x
  mul_apply : ∀ (B : Type) [CommRing B] [Algebra k B] (g h : Point k R B) (x : B ⊗[k] D),
    push B (g * h) x = push B g (push B h x)
  natural : ∀ {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (f : B →ₐ[k] C) (g : Point k R B) (x : B ⊗[k] D),
    let base := Algebra.TensorProduct.map f (AlgHom.id k D)
    base (push B g x) = push C (toConv (f.comp g.ofConv)) (base x)

variable {k R D : Type} [Field k] [CommRing R] [CommRing D]
  [HopfAlgebra k R] [HopfAlgebra k D]

/-- The original coordinate pullback, written as an R-valued linear form. -/
noncomputable def coordPullback (act : LeftAction k R D) (φ : Module.Dual k D) :
    Module.Dual R (R ⊗[k] D) :=
  (((Algebra.ofId k R).toLinearMap.comp φ).liftBaseChange R).comp
    (act.push R (toConv (AlgHom.id k R))).toLinearMap

/-- The tensor-hom pairing that identifies a map with the coordinate transpose. -/
def IsTranspose (act : LeftAction k R D) (δ : D →ₐ[k] D ⊗[k] R) : Prop :=
  ∀ (φ : Module.Dual k D) (h : Module.Dual k R) (d : D),
    h (coordPullback act φ (1 ⊗ₜ[k] d)) =
      TensorProduct.dualDistrib k D R (φ ⊗ₜ[k] h) (δ d)

/-- Specialization of the proposed transposed coaction at a point of G. -/
noncomputable def specialize {B : Type} [CommRing B] [Algebra k B]
    (δ : D →ₐ[k] D ⊗[k] R) (g : Point k R B) : B ⊗[k] D →ₐ[B] B ⊗[k] D :=
  AlgHom.liftEquiv k B D (B ⊗[k] D)
    ((Algebra.TensorProduct.map g.ofConv (AlgHom.id k D)).comp
      ((Algebra.TensorProduct.comm k D R).toAlgHom.comp δ))

/-- A Cartier-dual point over B, expressed after base change to B. -/
abbrev Character (k D B : Type) [Field k] [CommRing D] [HopfAlgebra k D]
    [CommRing B] [Algebra k B] := WithConv (B ⊗[k] D →ₐ[B] B)

noncomputable def rightAct {B : Type} [CommRing B] [Algebra k B]
    (δ : D →ₐ[k] D ⊗[k] R) (χ : Character k D B) (g : Point k R B) : Character k D B :=
  toConv (χ.ofConv.comp (specialize δ g))

theorem main :
    ∀ {k R D : Type} [Field k] [CommRing R] [CommRing D]
      [HopfAlgebra k R] [HopfAlgebra k D] [Module.Finite k R] [Coalgebra.IsCocomm k D]
      (act : LeftAction k R D),
      ∃ δ : D →ₐ[k] D ⊗[k] R,
        IsTranspose act δ ∧
        (∀ δ' : D →ₐ[k] D ⊗[k] R, IsTranspose act δ' → δ' = δ) ∧
        ∀ (B : Type) [CommRing B] [Algebra k B] (χ ψ : Character k D B) (g h : Point k R B),
          (∀ x : B ⊗[k] D, rightAct δ χ g x = χ (act.push B g x)) ∧
          rightAct δ χ 1 = χ ∧
          rightAct δ (rightAct δ χ g) h = rightAct δ χ (g * h) ∧
          rightAct δ (1 : Character k D B) g = 1 ∧
          rightAct δ (χ * ψ) g = rightAct δ χ g * rightAct δ ψ g := by
  sorry

end OMA.S_mo_486692
