import Mathlib

/-!
# Zariski's Main Theorem for stacks

Source: https://mathoverflow.net/questions/137600

Asker text:
Let X be a separated Deligne Mumford stack of finite type over a base field k and Y be a proper
Deligne Mumford stack over k. Assume there is a quasifinite, representable, surjective and
smooth morphism f : X -> Y.
Is there a canonical way to write f as X -> Z -> Y where X -> Z is an open immersion and Z -> Y
is finite representable? That is to describe Z in terms of X, Y.
I am not sure Spec(C), where C is the integral closure of O_Y in f_* O_X works as in
Laumon-Moret-Bailly, or does it? Also, I am not assuming Y is normal so the Stein factorization
might not work.

READING CHOICES:
- Schemes over a field k are in particular Deligne-Mumford stacks over k with trivial stabilizers,
  and any morphism of schemes is representable. Thus a universal claim for all separated
  Deligne-Mumford stacks X of finite type over k, proper Deligne-Mumford stacks Y over k, and
  quasifinite representable surjective smooth morphisms f : X -> Y implies the same statement
  for all k-schemes (and any scheme counterexample refutes the stack question in full generality).
- The asker explicitly asks whether Z = Spec(C), where C is the integral closure of O_Y in
  f_* O_X, gives a finite morphism Z -> Y (so that f_* O_X is integral over O_Y with finite
  integral closure). In scheme terms, Z = Spec(C) is finite over Y if and only if for every
  affine open V of Y, the integral closure of Gamma(Y, V) in Gamma(X, f^{-1}(V)) is a finite
  Gamma(Y, V)-module.
- All scheme-theoretic hypotheses are formalized using Mathlib's native AlgebraicGeometry
  classes on Scheme.{0}: X -> Spec k is IsSeparated, QuasiCompact, and LocallyOfFiniteType;
  Y -> Spec k is IsProper; and f : X -> Y is QuasiCompact, LocallyQuasiFinite, surjective on
  underlying topological spaces, and Smooth.
-/

namespace OMA.S_mo_137600

open AlgebraicGeometry CategoryTheory

/-- If `X` is separated of finite type over `k`, `Y` is proper over `k`, and `f : X ⟶ Y` is a
quasifinite, surjective, smooth `k`-morphism of schemes, then for every affine open `V ⊆ Y` the
integral closure of `Γ(Y, V)` in `Γ(X, f ⁻¹ᵁ V)` is a finite `Γ(Y, V)`-module. -/
theorem main :
    ∀ (k : Type) [Field k]
      (X Y : Scheme.{0})
      (x : X ⟶ Scheme.Spec.obj (Opposite.op (CommRingCat.of k)))
      (y : Y ⟶ Scheme.Spec.obj (Opposite.op (CommRingCat.of k)))
      (f : X ⟶ Y),
      f ≫ y = x →
      IsSeparated x → QuasiCompact x → LocallyOfFiniteType x →
      IsProper y →
      QuasiCompact f → LocallyQuasiFinite f → Function.Surjective f.base → Smooth f →
      ∀ (V : Y.Opens), IsAffineOpen V →
        letI : Algebra Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := (f.app V).hom.toAlgebra
        Module.Finite Γ(Y, V) (integralClosure Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) := by
  sorry

end OMA.S_mo_137600
