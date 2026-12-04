import Mathlib

/-!
# Odd-degree unirational parametrization of a cubic threefold

Source: https://mathoverflow.net/questions/318811 (dhy)
Credit: @UNK57
-/

namespace OMA.S_mo_318811

open MvPolynomial

/-- The projective Jacobian criterion for a cubic hypersurface, tested on geometric points. -/
def IsSmoothCubic {K : Type} [Field K] (F : MvPolynomial (Fin 5) K) : Prop :=
  F ≠ 0 ∧ F.IsHomogeneous 3 ∧
    ∀ x : Fin 5 → AlgebraicClosure K,
      x ≠ 0 → eval₂ (algebraMap K (AlgebraicClosure K)) x F = 0 →
        ∃ i, eval₂ (algebraMap K (AlgebraicClosure K)) x (pderiv i F) ≠ 0

noncomputable abbrev RationalFunctionField (K : Type) [Field K] :=
  FractionRing (MvPolynomial (Fin 3) K)

/-- The affine equation obtained by setting the first homogeneous coordinate equal to one. -/
noncomputable def affineEquation {K : Type} [Field K] (F : MvPolynomial (Fin 5) K) :
    MvPolynomial (Fin 4) K :=
  aeval (Fin.cons 1 X : Fin 5 → MvPolynomial (Fin 4) K) F

/-- A dominant rational map from projective three-space is specified on the affine chart
by four rational functions. The kernel condition gives precisely the equation of the
image chart. The degree is the full function-field degree, including inseparable degree. -/
def HasOddDegreeParametrization {K : Type} [Field K] (F : MvPolynomial (Fin 5) K) : Prop :=
  ∃ f : Fin 4 → RationalFunctionField K,
    RingHom.ker (aeval f : MvPolynomial (Fin 4) K →ₐ[K] RationalFunctionField K).toRingHom =
      Ideal.span {affineEquation F} ∧
    let L := IntermediateField.adjoin K (Set.range f)
    FiniteDimensional L (RationalFunctionField K) ∧
      Odd (Module.finrank L (RationalFunctionField K))

/-- Does such an odd-degree parametrization exist over some field, of any characteristic? -/
theorem main :
    ∃ (K : Type) (inst : Field K),
      letI := inst
      ∃ F : MvPolynomial (Fin 5) K, IsSmoothCubic F ∧ HasOddDegreeParametrization F := by
  sorry

end OMA.S_mo_318811
