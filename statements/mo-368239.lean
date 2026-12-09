import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tame ramification and separability of the reduction

Source: https://mathoverflow.net/questions/368239

Let `K` be a non-archimedean local field with ring of integers `𝒪`, uniformizer `π`, and finite
residue field `k` of prime characteristic `p`. Let `φ : ℙ¹_K → ℙ¹_K` be a finite separable
morphism with tame ramification (all geometric ramification indices prime to `p`), let
`Φ : ℙ¹_𝒪 → ℙ¹_𝒪` be an extension of `φ` over `𝒪`, and let `φ̄ = Φ ×_𝒪 Id_k : ℙ¹_k → ℙ¹_k` be
its reduction to `k`. The question asks whether `φ̄` being non-constant (finite) implies that `φ̄`
is a separable morphism (the final clause writes `φ` as an evident slip for `φ̄`, since `φ` is
assumed separable from the start and the next sentence asks for the reduction to stay separable).

Conventions:
* Over any local ring `R`, `Pic(ℙ¹_R) ≅ ℤ` and every `R`-scheme endomorphism of
  `ℙ¹_R = Proj R[X₀, X₁]` is represented, uniquely up to `Rˣ`, by homogeneous polynomials
  `(F₀, F₁)` of common degree `d` in `R[X₀, X₁]` with no basepoints on `Proj R[X₀, X₁]`, meaning
  the irrelevant ideal `(X₀, X₁)` lies in the radical of `(F₀, F₁)` (`IsProj1Morphism d F₀ F₁`).
  Base change along `𝒪 → K` and `𝒪 → k` acts by `MvPolynomial.map`.
* Over a field `L`, an endomorphism `ψ = [F₀ : F₁] : ℙ¹_L → ℙ¹_L` is finite iff `1 ≤ d`,
  non-constant iff its rational function `F₀(t, 1) / F₁(t, 1) ∈ L(t)` does not lie in `L`, and
  separable iff the induced function-field extension `L(t) / L(ψ(t))` is separable.
* At a geometric point `[a : b] ∈ ℙ¹(K̄)` (`a ≠ 0 ∨ b ≠ 0`), the ramification index of
  `φ = [P₀ : P₁]` is the multiplicity of `b X₀ - a X₁` in `P₁(a, b) P₀ - P₀(a, b) P₁` inside
  `K̄[X₀, X₁]`; tame ramification requires every such index to be coprime to `p`.
-/

namespace OMA.S_mo_368239

/-- A pair `(F₀, F₁)` of homogeneous degree-`d` polynomials in `R[X₀, X₁]` defines a
basepoint-free endomorphism `[F₀ : F₁] : ℙ¹_R → ℙ¹_R` over `R`. -/
def IsProj1Morphism {R : Type*} [CommRing R] (d : ℕ)
    (F₀ F₁ : MvPolynomial (Fin 2) R) : Prop :=
  F₀.IsHomogeneous d ∧ F₁.IsHomogeneous d ∧
    Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R)) ≤
      (Ideal.span ({F₀, F₁} : Set (MvPolynomial (Fin 2) R))).radical

/-- A finite endomorphism `[F₀ : F₁] : ℙ¹_L → ℙ¹_L` of positive degree `d ≥ 1`. -/
def IsFiniteProj1Morphism {L : Type*} [Field L] (d : ℕ)
    (F₀ F₁ : MvPolynomial (Fin 2) L) : Prop :=
  1 ≤ d ∧ IsProj1Morphism d F₀ F₁

/-- An `𝒪`-morphism `[F₀ : F₁] : ℙ¹_𝒪 → ℙ¹_𝒪` extends `[P₀ : P₁] : ℙ¹_K → ℙ¹_K` when its base
change to `K` agrees with `(P₀, P₁)` up to a common unit of `K`. -/
def ExtendsProj1Morphism {𝒪 K : Type*} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    (F₀ F₁ : MvPolynomial (Fin 2) 𝒪) (P₀ P₁ : MvPolynomial (Fin 2) K) : Prop :=
  ∃ u : Kˣ,
    MvPolynomial.map (algebraMap 𝒪 K) F₀ = MvPolynomial.C (u : K) * P₀ ∧
    MvPolynomial.map (algebraMap 𝒪 K) F₁ = MvPolynomial.C (u : K) * P₁

/-- Dehomogenization `F(t, 1) ∈ L[t]` of `F ∈ L[X₀, X₁]` on the affine chart `X₁ = 1`. -/
noncomputable def affineDehomog {L : Type*} [CommRing L]
    (F : MvPolynomial (Fin 2) L) : Polynomial L :=
  MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 1) F

/-- The rational function `F₀(t, 1) / F₁(t, 1) ∈ L(t)` associated to `[F₀ : F₁] : ℙ¹_L → ℙ¹_L`. -/
noncomputable def rationalMap {L : Type*} [Field L]
    (F₀ F₁ : MvPolynomial (Fin 2) L) : RatFunc L :=
  algebraMap (Polynomial L) (RatFunc L) (affineDehomog F₀) /
    algebraMap (Polynomial L) (RatFunc L) (affineDehomog F₁)

/-- An endomorphism `[F₀ : F₁] : ℙ¹_L → ℙ¹_L` is non-constant when its rational function does not
lie in the constant subfield `L ⊆ L(t)`. -/
def IsNonconstantProj1Morphism {L : Type*} [Field L]
    (F₀ F₁ : MvPolynomial (Fin 2) L) : Prop :=
  rationalMap F₀ F₁ ∉ Set.range (algebraMap L (RatFunc L))

/-- A finite endomorphism `[F₀ : F₁] : ℙ¹_L → ℙ¹_L` is separable when the induced function-field
extension `L(t) / L(F₀(t, 1) / F₁(t, 1))` is separable. -/
def IsSeparableProj1Morphism {L : Type*} [Field L]
    (F₀ F₁ : MvPolynomial (Fin 2) L) : Prop :=
  Algebra.IsSeparable
    ↥(IntermediateField.adjoin L ({rationalMap F₀ F₁} : Set (RatFunc L)))
    (RatFunc L)

/-- The linear form `b X₀ - a X₁` vanishing at the projective point `[a : b] ∈ ℙ¹(L)`. -/
noncomputable def pointLinearForm {L : Type*} [CommRing L]
    (a b : L) : MvPolynomial (Fin 2) L :=
  MvPolynomial.C b * MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1

/-- The homogeneous fiber form `G₁(a, b) G₀ - G₀(a, b) G₁` cutting out the scheme-theoretic fiber
of `[G₀ : G₁]` through `[a : b]`. -/
noncomputable def fiberForm {L : Type*} [CommRing L]
    (G₀ G₁ : MvPolynomial (Fin 2) L) (a b : L) : MvPolynomial (Fin 2) L :=
  MvPolynomial.C (MvPolynomial.eval (Fin.cases a (fun _ => b)) G₁) * G₀ -
    MvPolynomial.C (MvPolynomial.eval (Fin.cases a (fun _ => b)) G₀) * G₁

/-- The geometric ramification index of `[P₀ : P₁] : ℙ¹_K → ℙ¹_K` at `[a : b] ∈ ℙ¹(K̄)`. -/
noncomputable def ramificationIndex {K : Type*} [Field K]
    (P₀ P₁ : MvPolynomial (Fin 2) K) (a b : AlgebraicClosure K) : ℕ :=
  multiplicity (pointLinearForm a b)
    (fiberForm
      (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P₀)
      (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P₁) a b)

/-- A finite endomorphism `[P₀ : P₁] : ℙ¹_K → ℙ¹_K` is tamely ramified with respect to residue
characteristic `p` when its ramification index at every geometric point `[a : b] ∈ ℙ¹(K̄)` is
coprime to `p`. -/
def IsTamelyRamified {K : Type*} [Field K] (p : ℕ)
    (P₀ P₁ : MvPolynomial (Fin 2) K) : Prop :=
  ∀ a b : AlgebraicClosure K, a ≠ 0 ∨ b ≠ 0 → Nat.Coprime (ramificationIndex P₀ P₁ a b) p

/-- Affirmative statement of MathOverflow 368239: for every non-archimedean local field `K` with
ring of integers `𝒪`, uniformizer `π`, and finite residue field `k` of prime characteristic `p`,
if a finite separable tamely ramified morphism `φ : ℙ¹_K → ℙ¹_K` extends to a morphism
`Φ : ℙ¹_𝒪 → ℙ¹_𝒪` whose reduction `φ̄ = Φ ×_𝒪 Id_k : ℙ¹_k → ℙ¹_k` is non-constant, then `φ̄` is
separable. -/
theorem main :
    ∀ (K 𝒪 : Type) [Field K] [CommRing 𝒪] [IsLocalRing 𝒪]
      [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
      [Finite (IsLocalRing.ResidueField 𝒪)] (π : 𝒪) (p : ℕ)
      [CharP (IsLocalRing.ResidueField 𝒪) p] (hdom : IsDomain 𝒪),
      @IsDiscreteValuationRing 𝒪 _ hdom → Irreducible π → p.Prime →
      ∀ (d : ℕ) (P₀ P₁ : MvPolynomial (Fin 2) K) (F₀ F₁ : MvPolynomial (Fin 2) 𝒪),
        IsFiniteProj1Morphism d P₀ P₁ →
        IsSeparableProj1Morphism P₀ P₁ →
        IsTamelyRamified p P₀ P₁ →
        IsProj1Morphism d F₀ F₁ →
        ExtendsProj1Morphism F₀ F₁ P₀ P₁ →
        IsNonconstantProj1Morphism
          (MvPolynomial.map (IsLocalRing.residue 𝒪) F₀)
          (MvPolynomial.map (IsLocalRing.residue 𝒪) F₁) →
        IsSeparableProj1Morphism
          (MvPolynomial.map (IsLocalRing.residue 𝒪) F₀)
          (MvPolynomial.map (IsLocalRing.residue 𝒪) F₁) := by
  sorry

end OMA.S_mo_368239
