import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Basic

/-!
# Extensions of completely positive mappings

Source: https://mathoverflow.net/questions/104373

Let `1_H ∈ A ⊆ B ⊆ closure_SOT(A) ⊆ B(H)` be unital `C*`-subalgebras of bounded linear operators
on a complex Hilbert space `H`, and let `φ : B → A` be a `⋆`-epimorphism with `φ² = φ`.

* **Question 1.** Suppose `A` is an `AW*`-algebra and `{x_α} ⊆ B_sa` is a norm-bounded monotone
  increasing pairwise commuting net with strong limit `x ∈ closure_SOT(A) \ B`. Let `y` be a least
  upper bound for `{φ(x_α)}` in a maximal abelian `C*`-subalgebra of `A` containing `{φ(x_α)}`,
  and let `φ̃ : span(B ∪ {x}) → A` be the linear extension of `φ` with `φ̃(x) = y`. Is `φ̃`
  `2`-positive? If not, does `2`-positivity hold when `A` is a monotone complete `C*`-algebra?
* **Question 2.** Suppose `A` is a monotone complete `C*`-algebra and `{x_α} ⊆ B_sa` is a
  norm-bounded monotone increasing pairwise commuting net with strong limit
  `x ∈ closure_SOT(A) \ B`, and let `z` be the strong limit of `{φ(x_α)}` in `closure_SOT(A)`. Is
  the linear extension `φ̃ : span(B ∪ {x}) → span(A ∪ {z})` of `φ` with `φ̃(x) = z` `2`-positive?
-/

namespace OMA.S_mo_104373

/-- Closure of a set of bounded operators in the strong operator topology (the topology induced by
all point evaluations `T ↦ T v` for `v : H`). -/
def sotClosure {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  @closure (H →L[ℂ] H)
    (⨅ v : H, TopologicalSpace.induced (fun T : H →L[ℂ] H => T v) inferInstance) S

/-- Convergence of a net of bounded operators in the strong operator topology. -/
def TendstoSOT {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type} [Preorder ι] (xNet : ι → H →L[ℂ] H) (x : H →L[ℂ] H) : Prop :=
  ∀ v : H, Filter.Tendsto (fun i => xNet i v) Filter.atTop (nhds (x v))

/-- The standard operator (Loewner) order `S ≤ T` on `H →L[ℂ] H`. -/
def OpLE {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S T : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint (T - S) ∧ ∀ v : H, 0 ≤ (@inner ℂ H _ v ((T - S) v)).re

/-- The self-adjoint part `S_sa` of a subset `S ⊆ H →L[ℂ] H`. -/
def selfAdjointPart {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {a ∈ S | IsSelfAdjoint a}

/-- `y` is a least upper bound of `E` in `S_sa` with respect to the operator order. -/
def IsLUBIn {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S E : Set (H →L[ℂ] H)) (y : H →L[ℂ] H) : Prop :=
  y ∈ selfAdjointPart S ∧
    (∀ e ∈ E, OpLE e y) ∧
    (∀ u ∈ selfAdjointPart S, (∀ e ∈ E, OpLE e u) → OpLE y u)

/-- A self-adjoint projection (`e² = e = e⋆`). -/
def IsStarProjection {R : Type} [Mul R] [Star R] (e : R) : Prop :=
  e * e = e ∧ star e = e

/-- A unital `C*`-subalgebra `A ⊆ B(H)` is an `AW*`-algebra (Kaplansky) if every subset `S ⊆ A`
has right annihilator in `A` of the form `e A` for a projection `e ∈ A`. -/
def IsAWStarAlgebra {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  IsClosed (A : Set (H →L[ℂ] H)) ∧
    ∀ S : Set (H →L[ℂ] H), S ⊆ (A : Set (H →L[ℂ] H)) →
      ∃ e ∈ A, IsStarProjection e ∧
        {a ∈ (A : Set (H →L[ℂ] H)) | ∀ s ∈ S, s * a = 0} =
          (fun a => e * a) '' (A : Set (H →L[ℂ] H))

/-- A unital `C*`-subalgebra `A ⊆ B(H)` is a monotone complete `C*`-algebra if every norm-bounded
monotone increasing net in `A_sa` has a least upper bound in `A_sa`. -/
def IsMonotoneCompleteCStar {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  IsClosed (A : Set (H →L[ℂ] H)) ∧
    ∀ (ι : Type) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (f : ι → H →L[ℂ] H),
      (∀ i, f i ∈ selfAdjointPart (A : Set (H →L[ℂ] H))) →
      (∃ M : ℝ, ∀ i, ‖f i‖ ≤ M) →
      (∀ ⦃i j⦄, i ≤ j → OpLE (f i) (f j)) →
      ∃ y : H →L[ℂ] H, IsLUBIn (A : Set (H →L[ℂ] H)) (Set.range f) y

/-- `C` is a maximal abelian `C*`-subalgebra of `A`. -/
def IsMASA {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C A : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  C ≤ A ∧ IsClosed (C : Set (H →L[ℂ] H)) ∧
    (∀ a ∈ C, ∀ b ∈ C, Commute a b) ∧
    ∀ D : StarSubalgebra ℂ (H →L[ℂ] H),
      C ≤ D → D ≤ A → IsClosed (D : Set (H →L[ℂ] H)) →
        (∀ a ∈ D, ∀ b ∈ D, Commute a b) → D = C

/-- The image net `i ↦ φ(x_i)` for a net `xNet` taking values in `B`. -/
noncomputable def imageNet {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : StarSubalgebra ℂ (H →L[ℂ] H)} (φ : B →⋆ₐ[ℂ] B)
    {ι : Type} (xNet : ι → H →L[ℂ] H) (hxB : ∀ i, xNet i ∈ B) (i : ι) : H →L[ℂ] H :=
  (φ ⟨xNet i, hxB i⟩ : H →L[ℂ] H)

/-- The `ℂ`-linear span `span(B ∪ {x})` in `H →L[ℂ] H` (without products with `x`). -/
def spanWith {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H →L[ℂ] H) : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ ((B : Set (H →L[ℂ] H)) ∪ {x})

/-- `φTilde : span(B ∪ {x}) →ₗ[ℂ] B(H)` is the linear extension of `φ` sending `x` to `w` and
taking values in `T`. -/
def IsLinearExtensionInto {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : StarSubalgebra ℂ (H →L[ℂ] H)) (T : Set (H →L[ℂ] H))
    (φ : B →⋆ₐ[ℂ] B) (x w : H →L[ℂ] H)
    (φTilde : spanWith B x →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  (∀ s : spanWith B x, φTilde s ∈ T) ∧
    (∀ (b : B) (hb : (b : H →L[ℂ] H) ∈ spanWith B x),
      φTilde ⟨(b : H →L[ℂ] H), hb⟩ = (φ b : H →L[ℂ] H)) ∧
    (∀ hx : x ∈ spanWith B x, φTilde ⟨x, hx⟩ = w)

/-- Positivity of a `2 × 2` operator matrix `S ∈ M_2(B(H))` acting on `H ⊕ H`. -/
def IsMatrix2Positive {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)) : Prop :=
  (∀ i j : Fin 2, star (S j i) = S i j) ∧
    ∀ v : Fin 2 → H,
      0 ≤ (∑ i : Fin 2, ∑ j : Fin 2, @inner ℂ H _ (v i) (S i j (v j))).re

/-- A linear map `ψ` on an operator subspace `E ⊆ B(H)` is `2`-positive if its `2 × 2` matrix
amplification maps positive matrices to positive matrices. -/
def IsTwoPositive {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Submodule ℂ (H →L[ℂ] H)} (ψ : E →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ S : Matrix (Fin 2) (Fin 2) E,
    IsMatrix2Positive (fun i j => (S i j : H →L[ℂ] H)) →
    IsMatrix2Positive (fun i j => ψ (S i j))

/-- Question 1 (for `AW*`-algebras): `2`-positivity of `φ̃` with `φ̃(x) = y`. -/
def Question1AWStar : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : StarSubalgebra ℂ (H →L[ℂ] H)),
    IsAWStarAlgebra A →
    IsClosed (B : Set (H →L[ℂ] H)) →
    A ≤ B →
    (B : Set (H →L[ℂ] H)) ⊆ sotClosure (A : Set (H →L[ℂ] H)) →
    ∀ (φ : B →⋆ₐ[ℂ] B),
      Set.range (fun b : B => (φ b : H →L[ℂ] H)) = (A : Set (H →L[ℂ] H)) →
      (∀ b : B, φ (φ b) = φ b) →
      ∀ (ι : Type) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (xNet : ι → H →L[ℂ] H) (hxB : ∀ i, xNet i ∈ B),
        (∀ i, IsSelfAdjoint (xNet i)) →
        (∃ M : ℝ, ∀ i, ‖xNet i‖ ≤ M) →
        (∀ ⦃i j⦄, i ≤ j → OpLE (xNet i) (xNet j)) →
        (∀ i j, Commute (xNet i) (xNet j)) →
        ∀ (x : H →L[ℂ] H),
          x ∈ sotClosure (A : Set (H →L[ℂ] H)) \ (B : Set (H →L[ℂ] H)) →
          TendstoSOT xNet x →
          ∀ (C : StarSubalgebra ℂ (H →L[ℂ] H)) (y : H →L[ℂ] H),
            IsMASA C A →
            Set.range (imageNet φ xNet hxB) ⊆ (C : Set (H →L[ℂ] H)) →
            IsLUBIn (C : Set (H →L[ℂ] H)) (Set.range (imageNet φ xNet hxB)) y →
            ∀ (φTilde : spanWith B x →ₗ[ℂ] (H →L[ℂ] H)),
              IsLinearExtensionInto B (A : Set (H →L[ℂ] H)) φ x y φTilde →
              IsTwoPositive φTilde

/-- Question 1 (for monotone complete `C*`-algebras): `2`-positivity of `φ̃` with `φ̃(x) = y`. -/
def Question1MonotoneComplete : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : StarSubalgebra ℂ (H →L[ℂ] H)),
    IsMonotoneCompleteCStar A →
    IsClosed (B : Set (H →L[ℂ] H)) →
    A ≤ B →
    (B : Set (H →L[ℂ] H)) ⊆ sotClosure (A : Set (H →L[ℂ] H)) →
    ∀ (φ : B →⋆ₐ[ℂ] B),
      Set.range (fun b : B => (φ b : H →L[ℂ] H)) = (A : Set (H →L[ℂ] H)) →
      (∀ b : B, φ (φ b) = φ b) →
      ∀ (ι : Type) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (xNet : ι → H →L[ℂ] H) (hxB : ∀ i, xNet i ∈ B),
        (∀ i, IsSelfAdjoint (xNet i)) →
        (∃ M : ℝ, ∀ i, ‖xNet i‖ ≤ M) →
        (∀ ⦃i j⦄, i ≤ j → OpLE (xNet i) (xNet j)) →
        (∀ i j, Commute (xNet i) (xNet j)) →
        ∀ (x : H →L[ℂ] H),
          x ∈ sotClosure (A : Set (H →L[ℂ] H)) \ (B : Set (H →L[ℂ] H)) →
          TendstoSOT xNet x →
          ∀ (C : StarSubalgebra ℂ (H →L[ℂ] H)) (y : H →L[ℂ] H),
            IsMASA C A →
            Set.range (imageNet φ xNet hxB) ⊆ (C : Set (H →L[ℂ] H)) →
            IsLUBIn (C : Set (H →L[ℂ] H)) (Set.range (imageNet φ xNet hxB)) y →
            ∀ (φTilde : spanWith B x →ₗ[ℂ] (H →L[ℂ] H)),
              IsLinearExtensionInto B (A : Set (H →L[ℂ] H)) φ x y φTilde →
              IsTwoPositive φTilde

/-- Question 2 (for monotone complete `C*`-algebras): `2`-positivity of `φ̃` with `φ̃(x) = z`,
where `z` is the strong limit of `{φ(x_α)}` in `closure_SOT(A)`. -/
def Question2 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : StarSubalgebra ℂ (H →L[ℂ] H)),
    IsMonotoneCompleteCStar A →
    IsClosed (B : Set (H →L[ℂ] H)) →
    A ≤ B →
    (B : Set (H →L[ℂ] H)) ⊆ sotClosure (A : Set (H →L[ℂ] H)) →
    ∀ (φ : B →⋆ₐ[ℂ] B),
      Set.range (fun b : B => (φ b : H →L[ℂ] H)) = (A : Set (H →L[ℂ] H)) →
      (∀ b : B, φ (φ b) = φ b) →
      ∀ (ι : Type) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (xNet : ι → H →L[ℂ] H) (hxB : ∀ i, xNet i ∈ B),
        (∀ i, IsSelfAdjoint (xNet i)) →
        (∃ M : ℝ, ∀ i, ‖xNet i‖ ≤ M) →
        (∀ ⦃i j⦄, i ≤ j → OpLE (xNet i) (xNet j)) →
        (∀ i j, Commute (xNet i) (xNet j)) →
        ∀ (x z : H →L[ℂ] H),
          x ∈ sotClosure (A : Set (H →L[ℂ] H)) \ (B : Set (H →L[ℂ] H)) →
          TendstoSOT xNet x →
          z ∈ sotClosure (A : Set (H →L[ℂ] H)) →
          TendstoSOT (imageNet φ xNet hxB) z →
          ∀ (φTilde : spanWith B x →ₗ[ℂ] (H →L[ℂ] H)),
            IsLinearExtensionInto B (spanWith A z : Set (H →L[ℂ] H)) φ x z φTilde →
            IsTwoPositive φTilde

/-- MathOverflow 104373: Is the linear extension `φ̃` of `φ` always `2`-positive in Question 1
(for `AW*`-algebras or for monotone complete `C*`-algebras) or in Question 2 (for monotone
complete `C*`-algebras)? -/
theorem main :
    Question1AWStar ∨ Question1MonotoneComplete ∨ Question2 := by
  sorry

end OMA.S_mo_104373
