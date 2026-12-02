import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the sparse one-power-slack growth bound for meromorphic continuations of elliptic-curve
L-functions over number fields into three disjoint algebraic rank regimes:
- `H1`: rank 0, requiring only an at-most-simple-pole bound `‖t * L (1 + t)‖ ≤ C` frequently.
- `H2`: rank 1, requiring only frequent boundedness `‖L (1 + t)‖ ≤ C` near `s = 1`.
- `H3`: higher rank (`≥ 2`), requiring frequent vanishing of order at least `r - 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H2_R1

open Filter Topology

/-- At-most-simple-pole sparse bound near `s = 1` for rank-0 elliptic curves. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.«Point» = 0 →
    ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      ‖(1 / ((n : ℂ) + 1)) * L (1 + 1 / ((n : ℂ) + 1))‖ ≤ C

/-- Frequent boundedness near `s = 1` for rank-1 elliptic curves. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.«Point» = 1 →
    ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      ‖L (1 + 1 / ((n : ℂ) + 1))‖ ≤ C

/-- One-power-slack sparse vanishing bound near `s = 1` for higher-rank (`≥ 2`) elliptic curves. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.«Point» →
    ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      ‖(1 / ((n : ℂ) + 1)) ^ (1 - (Module.finrank ℤ E.«Point» : ℤ)) *
        L (1 + 1 / ((n : ℂ) + 1))‖ ≤ C

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  by_cases hr0 : Module.finrank ℤ E.«Point» = 0
  · obtain ⟨C, hC⟩ := h1 K E L hL hr0
    refine ⟨C, hC.mono fun n hn => ?_⟩
    dsimp only
    rw [hr0]
    simpa only [Nat.cast_zero, sub_zero, zpow_one] using hn
  · by_cases hr1 : Module.finrank ℤ E.«Point» = 1
    · obtain ⟨C, hC⟩ := h2 K E L hL hr1
      refine ⟨C, hC.mono fun n hn => ?_⟩
      dsimp only
      rw [hr1]
      simpa only [Nat.cast_one, sub_self, zpow_zero, one_mul] using hn
    · exact h3 K E L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H2_R1
