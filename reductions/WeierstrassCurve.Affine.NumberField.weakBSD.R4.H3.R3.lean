import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3
-- Credit: @LiJiaHua1024

/-!
# Three-way split of the one-unit BSD rank window

Separates the three independent components of the one-unit window
`|ord_{s=1} L(E/K, s) - rank(E/K)| ≤ 1` over arbitrary number fields:
- `H1`: finiteness of the central meromorphic order `meromorphicOrderAt L 1`
  (directly approachable from `HasMeromorphicContinuation` in Mathlib).
- `H2`: lower bound `(rank E/K : ℤ) - 1 ≤ m` (bounding Mordell–Weil rank
  from above in terms of the analytic order, the descent/Kolyvagin direction).
- `H3`: upper bound `m ≤ (rank E/K : ℤ) + 1` (bounding the analytic order
  from above in terms of Mordell–Weil rank, the Gross–Zagier direction).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R3

/-- The central meromorphic order at `s = 1` is a finite integer. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ)

/-- Lower bound of the one-unit window: `rank(E/K) - 1 ≤ ord_{s=1} L(E/K, s)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      (Module.finrank ℤ E.Point : ℤ) - 1 ≤ m

/-- Upper bound of the one-unit window: `ord_{s=1} L(E/K, s) ≤ rank(E/K) + 1`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H3 := by
  intro hfin hlo hhi K _ _ _ E _ L hL
  obtain ⟨m, hm⟩ := @hfin K _ _ _ E _ L hL
  exact ⟨m, hm, @hlo K _ _ _ E _ L hL m hm, @hhi K _ _ _ E _ L hL m hm⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R3
