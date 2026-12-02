import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R1.H1`

Proves Riemann's removable singularity criterion for meromorphic functions: if `meromorphicOrderAt G z < 0`,
then `G` tends to `Bornology.cobounded ℂ` (so `‖G w‖ → ∞`) along `𝓝[≠] z`, contradicting any
eventual upper bound `‖G w‖ ≤ C` on `𝓝[≠] z`.
-/

open Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1.H1 := by
  intro G z _ ⟨C, hC⟩
  by_contra hlt
  push Not at hlt
  have htop : Tendsto (fun w : ℂ => ‖G w‖) (𝓝[≠] z) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hlt)
  have hgt : ∀ᶠ w in 𝓝[≠] z, C + 1 ≤ ‖G w‖ :=
    htop.eventually (Filter.eventually_ge_atTop (C + 1))
  have hfalse : ∀ᶠ w in 𝓝[≠] z, False := by
    filter_upwards [hC, hgt] with w hw1 hw2
    linarith
  obtain ⟨_, h⟩ := hfalse.exists
  exact h
