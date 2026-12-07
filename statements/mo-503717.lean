import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Universally adhesive pairs and adic spaces

Source: https://mathoverflow.net/questions/503717

Let $V$ be a valuation ring of rank one and let $\varpi \in V$ be a pseudo-uniformizer, so that
$(V, (\varpi))$ is a topologically universally adhesive pair in the sense of Fujiwara and Kato
(*Foundations of Rigid Geometry I*, Chapter 0, Section 8.5) and every $V$-algebra $A$
topologically of finite type over $V$ induces a topologically universally adhesive pair
$(A, (\varpi) A)$. Letting $A^+$ denote the integral closure of $A$ in $A[1/\varpi]$, is it still
true that $(A^+, (\varpi) A^+)$ is topologically universally adhesive?
-/

universe u

namespace OMA.S_mo_503717

/-- The `I`-torsion submodule `M_{I-tors} = {m ∈ M | ∃ n : ℕ, I^n • m = 0}` of an `R`-module `M`
(Fujiwara-Kato, *Foundations of Rigid Geometry I*, Chapter 0, Section 8.5). -/
def iTorsionSubmodule {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {m : M | ∃ n : ℕ, ∀ r ∈ I ^ n, r • m = 0}
  zero_mem' := ⟨0, fun r _ => smul_zero r⟩
  add_mem' := fun {m₁ m₂} ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ =>
    ⟨n₁ + n₂, fun r hr =>
      (smul_add r m₁ m₂).trans
        ((congrArg₂ (· + ·)
          (h₁ r (Ideal.pow_le_pow_right (Nat.le_add_right n₁ n₂) hr))
          (h₂ r (Ideal.pow_le_pow_right (Nat.le_add_left n₂ n₁) hr))).trans (add_zero 0))⟩
  smul_mem' := fun c {m} ⟨n, h⟩ =>
    ⟨n, fun r hr => (smul_comm r c m).trans ((congrArg (c • ·) (h r hr)).trans (smul_zero c))⟩

/-- The punctured spectrum `Spec(R) \ V(I)` is Noetherian: when `I` is finitely generated,
`Spec(R) \ V(I)` is quasi-compact and covered by the affine opens `D(f) = Spec(R[1/f])` for
`f ∈ I`, so it is Noetherian if and only if `Localization.Away f` is Noetherian for all `f ∈ I`. -/
def IsPuncturedSpecNoetherian {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  ∀ f ∈ I, IsNoetherianRing (Localization.Away f)

/-- A pair `(R, I)` of a commutative ring and a finitely generated ideal is *adhesive* (or `R` is
`I`-adically adhesive) if `Spec(R) \ V(I)` is Noetherian and, for every finitely generated
`R`-module `M`, the `I`-torsion submodule `M_{I-tors}` is finitely generated over `R`
(Fujiwara-Kato, Definition 0.8.5.4). -/
def IsAdhesivePair (R : Type u) [CommRing R] (I : Ideal R) : Prop :=
  I.FG ∧ IsPuncturedSpecNoetherian I ∧
    ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Module.Finite R M → Module.Finite R (iTorsionSubmodule I M)

/-- A pair `(R, I)` is *universally adhesive* if `(R[X_1, ..., X_d], I R[X_1, ..., X_d])` is
adhesive for every `d ≥ 0` (Fujiwara-Kato, Definition 0.8.5.4). -/
def IsUniversallyAdhesivePair (R : Type u) [CommRing R] (I : Ideal R) : Prop :=
  ∀ d : ℕ, IsAdhesivePair (MvPolynomial (Fin d) R) (Ideal.map MvPolynomial.C I)

/-- The restricted polynomial algebra `R̂⟨X_1, ..., X_d⟩`, defined as the `I`-adic completion of
the polynomial ring `R[X_1, ..., X_d]`. -/
abbrev RestrictedPoly (R : Type u) [CommRing R] (I : Ideal R) (d : ℕ) : Type u :=
  AdicCompletion (Ideal.map (MvPolynomial.C : R →+* MvPolynomial (Fin d) R) I)
    (MvPolynomial (Fin d) R)

/-- A pair `(R, I)` is *topologically universally adhesive* (t.u. adhesive) if `(R, I)` is
universally adhesive and `(R̂⟨X_1, ..., X_d⟩, I R̂⟨X_1, ..., X_d⟩)` is adhesive for every `d ≥ 0`
(Fujiwara-Kato, Chapter 0, Section 8.5). -/
def IsTopUniversallyAdhesivePair (R : Type u) [CommRing R] (I : Ideal R) : Prop :=
  IsUniversallyAdhesivePair R I ∧
    ∀ d : ℕ, IsAdhesivePair (RestrictedPoly R I d)
      (Ideal.map (algebraMap R (RestrictedPoly R I d)) I)

/-- A commutative ring `V` is a valuation ring of rank one (height one) if it is a valuation
domain that is not a field and every nonzero prime ideal of `V` is maximal. -/
def IsRankOneValuationRing (V : Type*) [CommRing V] : Prop :=
  ∃ _ : IsDomain V, ValuationRing V ∧ ¬ IsField V ∧
    ∀ P : Ideal V, P.IsPrime → P ≠ ⊥ → P.IsMaximal

/-- An element `ϖ ∈ V` of a valuation ring is a *pseudo-uniformizer* if `ϖ` is a nonzero non-unit
such that `(ϖ)` is an ideal of definition for the valuation topology (every principal neighborhood
`(c)` with `c ≠ 0` contains `ϖ^n` for some `n : ℕ`). -/
def IsPseudoUniformizer {V : Type*} [CommRing V] (ϖ : V) : Prop :=
  ϖ ≠ 0 ∧ ¬ IsUnit ϖ ∧ ∀ c : V, c ≠ 0 → ∃ n : ℕ, c ∣ ϖ ^ n

/-- A `V`-algebra `A` is *topologically of finite type* over `(V, (ϖ))` if `A` is `ϖ`-adically
complete and separated and is a quotient `V`-algebra of `V⟨X_1, ..., X_n⟩` for some `n : ℕ`. -/
def IsTopologicallyFiniteType {V : Type u} [CommRing V] (ϖ : V)
    (A : Type u) [CommRing A] [Algebra V A] : Prop :=
  IsAdicComplete (Ideal.span {algebraMap V A ϖ}) A ∧
    ∃ (n : ℕ) (f : RestrictedPoly V (Ideal.span {ϖ}) n →ₐ[V] A), Function.Surjective f

/-- The integral closure `A⁺` of `A` in `A[1/ϖ]`. -/
abbrev integralPlus {V : Type u} [CommRing V] (ϖ : V)
    (A : Type u) [CommRing A] [Algebra V A] :
    Subalgebra A (Localization.Away (algebraMap V A ϖ)) :=
  integralClosure A (Localization.Away (algebraMap V A ϖ))

/-- The image of `ϖ` in `A⁺`. -/
noncomputable def plusUniformizer {V : Type u} [CommRing V] (ϖ : V)
    (A : Type u) [CommRing A] [Algebra V A] : integralPlus ϖ A :=
  algebraMap A (integralPlus ϖ A) (algebraMap V A ϖ)


/-- For every `ϖ`-adically complete rank-one valuation ring `V` with pseudo-uniformizer `ϖ` and
every `V`-algebra `A` topologically of finite type over `(V, (ϖ))`, is `(A⁺, (ϖ) A⁺)` still
topologically universally adhesive, where `A⁺` is the integral closure of `A` in `A[1/ϖ]`? -/
theorem main :
    ∀ (V : Type) [CommRing V],
      IsRankOneValuationRing V →
      ∀ ϖ : V, IsPseudoUniformizer ϖ →
      IsAdicComplete (Ideal.span {ϖ}) V →
      ∀ (A : Type) [CommRing A] [Algebra V A],
        IsTopologicallyFiniteType ϖ A →
        IsTopUniversallyAdhesivePair (integralPlus ϖ A)
          (Ideal.span {plusUniformizer ϖ A}) := by
  sorry

end OMA.S_mo_503717
