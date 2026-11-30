import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits the analytic-rank-one implication (meromorphic order 1 at `s = 1` implies a
non-torsion `K`-rational point) by the degree `[K : ℚ]` of the number field `K`:
- `H1`: `Module.finrank ℚ K = 1` (the `K ≃ ℚ` case, addressed by Gross–Zagier and
  Kolyvagin via modularity of elliptic curves over `ℚ`).
- `H2`: `1 < Module.finrank ℚ K` (proper number field extensions, where the rank-one
  weak BSD implication remains open in general).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R2

/-- Analytic rank 1 implies a non-torsion rational point over degree-1 number fields (`K ≃ ℚ`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    Module.finrank ℚ K = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

/-- Analytic rank 1 implies a non-torsion rational point over proper number field extensions. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    1 < Module.finrank ℚ K →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3.H2 := by
  intro h1 h2 K _ _ _ E _ L hcont hord
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h : Module.finrank ℚ K = 1
  · exact h1 K E L hcont hord h
  · exact h2 K E L hcont hord (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R2
