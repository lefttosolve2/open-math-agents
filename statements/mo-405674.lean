import Mathlib

/-!
# Quillen-Suslin theorem in a more general context

Source: https://mathoverflow.net/questions/405674

Let `A` be a finite-dimensional local Frobenius algebra over a field `k` that is Koszul
(modelled as a quadratic `k`-algebra `Q(V, R) = T(V) / ⟨R⟩` on a finite-dimensional
generating space `V` whose trivial module `k = A / A₊` admits a linear graded free
resolution). The question asks whether every finitely generated projective left module
over the Koszul dual `A^! = Q(V^*, R^⊥)` is free. We state the positive answer.
-/

namespace OMA.S_mo_405674

/-- Canonical embedding of `V ⊗[k] V` into `TensorAlgebra k V` as degree-2 tensors. -/
def quadEmb (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    TensorProduct k V V →ₗ[k] TensorAlgebra k V :=
  TensorProduct.lift
    (((LinearMap.mul k (TensorAlgebra k V)).comp (TensorAlgebra.ι k)).compl₂
      (TensorAlgebra.ι k))

/-- Generating relation for the quadratic quotient `T(V) / ⟨R⟩`. -/
def quadRel (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (R : Submodule k (TensorProduct k V V)) :
    TensorAlgebra k V → TensorAlgebra k V → Prop :=
  fun x y => x ∈ Submodule.map (quadEmb k V) R ∧ y = 0

/-- The quadratic `k`-algebra `T(V) / ⟨R⟩`. -/
abbrev QuadAlg (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (R : Submodule k (TensorProduct k V V)) : Type :=
  RingQuot (quadRel k V R)

/-- Orthogonal complement `R^⊥ ⊆ V^* ⊗[k] V^*` under `(f ⊗ g)(v ⊗ w) = f v * g w`. -/
def quadDualRel (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (R : Submodule k (TensorProduct k V V)) :
    Submodule k (TensorProduct k (Module.Dual k V) (Module.Dual k V)) :=
  LinearMap.ker
    ((LinearMap.lcomp k k R.subtype).comp (TensorProduct.dualDistrib k V V))

/-- The Koszul (quadratic) dual `A^! = T(V^*) / ⟨R^⊥⟩` of `A = T(V) / ⟨R⟩`. -/
abbrev KoszulDual (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (R : Submodule k (TensorProduct k V V)) : Type :=
  QuadAlg k (Module.Dual k V) (quadDualRel k V R)

/-- The degree-1 generating subspace `A_1` of `QuadAlg k V R`. -/
def quadDegOne (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (R : Submodule k (TensorProduct k V V)) : Submodule k (QuadAlg k V R) :=
  LinearMap.range
    ((RingQuot.mkAlgHom k (quadRel k V R)).toLinearMap.comp (TensorAlgebra.ι k))

/-- A `k`-algebra `A` is Frobenius if it admits a linear functional `f : A →ₗ[k] k`
whose associated bilinear form `(a, b) ↦ f (a * b)` is nondegenerate on both sides. -/
def IsFrobeniusAlg (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ f : A →ₗ[k] k,
    (∀ a : A, (∀ b : A, f (a * b) = 0) → a = 0) ∧
    (∀ b : A, (∀ a : A, f (a * b) = 0) → b = 0)

/-- A quadratic `k`-algebra `A = T(V) / ⟨R⟩` is Koszul if the trivial graded left
`A`-module `k = A / A₊` admits a linear graded free resolution
`⋯ → A ⊗ W_2 → A ⊗ W_1 → A ⊗ W_0 → A → k → 0` with each `W_i` finite-dimensional. -/
def IsKoszulQuadAlg (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (R : Submodule k (TensorProduct k V V)) : Prop :=
  ∃ (W : ℕ → Type) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Module k (W i))
    (_ : ∀ i, FiniteDimensional k (W i))
    (d₀ : TensorProduct k (QuadAlg k V R) (W 0) →ₗ[QuadAlg k V R] QuadAlg k V R)
    (d : ∀ i, TensorProduct k (QuadAlg k V R) (W (i + 1)) →ₗ[QuadAlg k V R]
      TensorProduct k (QuadAlg k V R) (W i)),
    (∀ w : W 0, d₀ ((1 : QuadAlg k V R) ⊗ₜ[k] w) ∈ quadDegOne k V R) ∧
    LinearMap.range d₀ =
      Submodule.span (QuadAlg k V R) (quadDegOne k V R : Set (QuadAlg k V R)) ∧
    (∀ i (w : W (i + 1)), d i ((1 : QuadAlg k V R) ⊗ₜ[k] w) ∈
      LinearMap.range (TensorProduct.map (quadDegOne k V R).subtype
        (LinearMap.id : W i →ₗ[k] W i))) ∧
    LinearMap.range (d 0) = LinearMap.ker d₀ ∧
    (∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i))

/-- MathOverflow 405674: for every finite-dimensional local Frobenius Koszul quadratic
algebra `A`, every finitely generated projective left module over its Koszul dual `A^!`
is free. -/
theorem main :
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (R : Submodule k (TensorProduct k V V)),
      FiniteDimensional k (QuadAlg k V R) →
      IsLocalRing (QuadAlg k V R) →
      IsFrobeniusAlg k (QuadAlg k V R) →
      IsKoszulQuadAlg k V R →
      ∀ (P : Type) [AddCommGroup P] [Module (KoszulDual k V R) P],
        Module.Finite (KoszulDual k V R) P →
        Module.Projective (KoszulDual k V R) P →
        Module.Free (KoszulDual k V R) P := by
  sorry

end OMA.S_mo_405674
