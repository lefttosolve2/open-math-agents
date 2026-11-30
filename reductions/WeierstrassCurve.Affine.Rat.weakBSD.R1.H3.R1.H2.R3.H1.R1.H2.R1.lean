import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1_H2_R1

open WeierstrassCurve NumberField IsDedekindDomain
-- Good reduction outside the support of an integral discriminant.
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ B : ℕ, 0 < B ∧
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Rat.HeightOneSpectrum.primesEquiv v).val.Coprime B → ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)

-- The reciprocal quadratic Euler factor gives the good prime-power recurrence.
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)),
  ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) → let p := (Rat.HeightOneSpectrum.primesEquiv v).val
         ∀ k : ℕ, E.LFunction (p^(k+2)) = E.LFunction p * E.LFunction (p^(k+1)) - p * E.LFunction (p^k)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1.H2 := by
  intro hg he E _
  obtain ⟨B, hB, hb⟩ := hg E
  refine ⟨B, hB, fun p hp hc => ?_⟩
  obtain ⟨v, hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp⟩
  have hp' : (Rat.HeightOneSpectrum.primesEquiv v).val = p := congrArg Subtype.val hv
  have hh := he E v (hb v (by simpa only [hp'] using hc))
  simpa only [hp'] using hh

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1_H2_R1
