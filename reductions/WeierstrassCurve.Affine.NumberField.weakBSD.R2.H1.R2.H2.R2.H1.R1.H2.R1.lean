import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R1.H2.R1 of local Euler factor invariance under K ~= Q
-- Credit: @meat-daemon-404
-- Splits local Euler factor transport along a ring equivalence K ~=+* Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Local Euler factor transport under K ~=+* Q for j in {0, 1728}.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (e : K ≃+* ℚ),
    (E.j = 0 ∨ E.j = 1728) →
    ∀ p : HeightOneSpectrum (𝓞 K),
      let q := (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)) p
      let A := E.map e.toRingHom
      (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K) =
        (A.baseChange (q.adicCompletion ℚ)).localEulerFactor (q.adicCompletionIntegers ℚ)

-- H2: Local Euler factor transport under K ~=+* Q for generic j outside {0, 1728}.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (e : K ≃+* ℚ),
    E.j ≠ 0 → E.j ≠ 1728 →
    ∀ p : HeightOneSpectrum (𝓞 K),
      let q := (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)) p
      let A := E.map e.toRingHom
      (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K) =
        (A.baseChange (q.adicCompletion ℚ)).localEulerFactor (q.adicCompletionIntegers ℚ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ e
  by_cases hj0 : E.j = 0
  · exact h1 K E e (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E e (Or.inr hj1728)
  exact h2 K E e hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H2_R1
