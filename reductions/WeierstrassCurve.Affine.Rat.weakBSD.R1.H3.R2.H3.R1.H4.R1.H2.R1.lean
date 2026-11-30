import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1
import Mathlib

open WeierstrassCurve
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H2_R1

-- standard: Heegner nonvanishing and Kolyvagin over a quadratic field
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ), HasseWeil.HasMeromorphicContinuation E L → r ≤ 1 → meromorphicOrderAt L 1 = (r : WithTop ℤ) → ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧ Finite (E.baseChange K).toAffine.tateShafarevich ∧ Module.finrank ℤ E.Point ≤ 1

-- standard: finite two-descent and quadratic restriction
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    Finite (E.baseChange K).toAffine.tateShafarevich → Finite E.tateShafarevich

-- two-primary:Lemma 2.1 and the functional equation
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ), HasseWeil.HasMeromorphicContinuation E L → r ≤ 1 → meromorphicOrderAt L 1 = (r : WithTop ℤ) → Finite E.tateShafarevich → Module.finrank ℤ E.Point % 2 = r % 2

-- standard: Mordell–Weil
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1.H2 := by
  intro hbound hres hpar hmw E _ L d hL ho hd
  obtain ⟨K,_,_,hK,hS,hr⟩ := hbound E L d hL hd ho
  have hs := hres E K hK hS
  have hp := hpar E L d hL hd ho hs
  exact ⟨hmw E, by omega, hs⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H2_R1
