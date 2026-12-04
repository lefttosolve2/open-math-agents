import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# A proper bound for pointwise polynomial ideal membership

Source: https://mathoverflow.net/questions/282156

We interpret membership at each evaluation point in the ideal extended to the limit ring,
as in Mark Spivakovsky's answer. Only the map from the chosen stage enters this condition.
A proper finitely generated bound exists exactly when some evaluation ideal is proper.
For maps that can send a generator from the stage maximal ideal to a unit, the bound can
fail. We include the two-stage example of the local ring of the affine line at the origin
and its fraction field with the constant stage polynomial given by the affine coordinate.
-/

open Polynomial

namespace OMA.S_mo_282156

def evaluationIdeal {K R A : Type} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] {n : ℕ}
    (toLimit : R →ₐ[K] A) (f : Fin n → R[X]) (k : K) : Ideal A :=
  (Ideal.span (Set.range fun i => (f i).eval (algebraMap K R k))).map toLimit.toRingHom

def HasProperBound {K R A : Type} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] {n : ℕ} (toLimit : R →ₐ[K] A) (f : Fin n → R[X]) : Prop :=
  ∃ I : Ideal A[X], I.FG ∧ I ≠ ⊤ ∧
    ∀ F : A[X], (∀ k : K, F.eval (algebraMap K A k) ∈ evaluationIdeal toLimit f k) → F ∈ I

noncomputable def origin : Ideal ℚ[X] := RingHom.ker (evalRingHom 0)

instance : origin.IsPrime := RingHom.ker_isPrime (evalRingHom (0 : ℚ))

abbrev LocalStage := Localization.AtPrime origin

abbrev StageFraction := FractionRing LocalStage

noncomputable instance : Algebra ℚ LocalStage :=
  ((algebraMap ℚ[X] LocalStage).comp C).toAlgebra

noncomputable instance : Algebra ℚ StageFraction :=
  ((algebraMap LocalStage StageFraction).comp (algebraMap ℚ LocalStage)).toAlgebra

noncomputable def stageToFraction : LocalStage →ₐ[ℚ] StageFraction :=
  { toRingHom := algebraMap LocalStage StageFraction
    commutes' := fun _ => rfl }

noncomputable def coordinate : LocalStage := algebraMap ℚ[X] LocalStage X

noncomputable def stageGenerator : Fin 1 → LocalStage[X] := fun _ => C coordinate

theorem main :
    (∀ (K R A : Type) [Field K] [Infinite K] [CommRing R] [CommRing A]
      [Algebra K R] [Algebra K A] (n : ℕ) (toLimit : R →ₐ[K] A) (f : Fin n → R[X]),
      HasProperBound toLimit f ↔ ∃ k : K, evaluationIdeal toLimit f k ≠ ⊤) ∧
    (∀ k : ℚ, (stageGenerator 0).eval (algebraMap ℚ LocalStage k) ∈
      IsLocalRing.maximalIdeal LocalStage) ∧
    ¬ HasProperBound stageToFraction stageGenerator := by
  sorry

end OMA.S_mo_282156

