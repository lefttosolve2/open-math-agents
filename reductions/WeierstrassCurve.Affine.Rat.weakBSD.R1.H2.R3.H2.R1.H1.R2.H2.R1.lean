import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2_H2_R1

-- standard: quadratic restriction and corestriction
def H1 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L], K ≤ L → K.relfinrank L = 2 → ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ r : (E.baseChange K).tateShafarevich →+ (E.baseChange L).tateShafarevich,
    ∀ x, r x = 0 → (2 : ℕ) • x = 0

-- standard: finite two-descent over a number field
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic],
    Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2.H2 := by
  intro hres hfin K L _ _ hKL hd E _
  obtain ⟨r,hr⟩ := hres K L hKL hd E
  let W := (E.baseChange K).toAffine
  letI : W.IsElliptic := ⟨by
    change IsUnit (E.map (algebraMap ℚ K)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _⟩
  haveI := hfin K W
  refine ⟨r,Set.finite_coe_iff.mp ?_⟩
  apply Finite.of_injective (fun x : r.ker ↦ (⟨x.val,hr x.val x.property⟩ : {x : W.tateShafarevich // (2 : ℕ) • x = 0}))
  intro x y h
  exact Subtype.ext (congrArg (fun u : {x : W.tateShafarevich // (2 : ℕ) • x = 0} ↦ u.val) h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2_H2_R1
