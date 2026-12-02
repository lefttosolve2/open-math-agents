import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R1.H2.R1.H1`

Replaces `meromorphicOrderAt L z₀` by `meromorphicOrderAt g z₀ = (analyticOrderAt g z₀).map (↑)`
via `meromorphicOrderAt_congr` and `AnalyticAt.meromorphicOrderAt_eq`, then applies
`natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero` and monotonicity of `ENat.map Nat.cast`.
-/

open Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro L g z₀ r hg hEq hvan
  rw [meromorphicOrderAt_congr hEq, hg.meromorphicOrderAt_eq]
  have hord : (r : ℕ∞) ≤ analyticOrderAt g z₀ :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mpr hvan
  have hmono : ((r : ℕ∞).map (Nat.cast : ℕ → ℤ)) ≤
      (analyticOrderAt g z₀).map (Nat.cast : ℕ → ℤ) :=
    ENat.map_natCast_strictMono.monotone hord
  rwa [ENat.map_natCast, WithTop.coe_natCast] at hmono
