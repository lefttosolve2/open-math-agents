import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Separates the coarse dyadic lower comparison in H2 into an arithmetic dyadic quotient growth
bound and a purely analytic dyadic L-function decay bound mediated by `2 ^ rank E(K)`:
- `H1`: Eventual dyadic quotient growth `2 ^ rank E(K) * D n ≤ D (n + 1)`.
- `H2`: Frequent dyadic L-function comparison `(3 / 8) * ‖L (z n)‖ ≤ 2 ^ rank E(K) * ‖L (z (n + 1))‖`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R2

open Filter Set
open scoped Topology

/-- Eventual dyadic lower growth of the Mordell-Weil quotient `E(K) / 2 ^ n E(K)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∀ᶠ n in atTop,
      (2 : ℝ) ^ (Module.finrank ℤ E.«Point») *
        (Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ n) : E.«Point» →+ E.«Point»).range) : ℝ) ≤
        (Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : E.«Point» →+ E.«Point»).range) : ℝ)

/-- Frequent dyadic lower comparison for `‖L(1 + 2 ^ (-n))‖` weighted by `2 ^ rank E(K)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ᶠ n in atTop,
      (3 / 8 : ℝ) * ‖L (1 + (2 : ℂ)⁻¹ ^ n)‖ ≤
        (2 : ℝ) ^ (Module.finrank ℤ E.«Point») * ‖L (1 + (2 : ℂ)⁻¹ ^ (n + 1))‖

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  dsimp only
  refine Filter.Frequently.mono (Filter.Frequently.and_eventually (h2 K E L hL) (h1 K E)) ?_
  rintro n ⟨ha, hd⟩
  have hD0 : (0 : ℝ) ≤
      (Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ n) : E.«Point» →+ E.«Point»).range) : ℝ) :=
    Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ ‖L (1 + (2 : ℂ)⁻¹ ^ (n + 1))‖ := norm_nonneg _
  calc
    (3 / 8 : ℝ) *
        (Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ n) : E.«Point» →+ E.«Point»).range) : ℝ) *
        ‖L (1 + (2 : ℂ)⁻¹ ^ n)‖
      = (Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ n) : E.«Point» →+ E.«Point»).range) : ℝ) *
          ((3 / 8 : ℝ) * ‖L (1 + (2 : ℂ)⁻¹ ^ n)‖) := by ring
    _ ≤ (Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ n) : E.«Point» →+ E.«Point»).range) : ℝ) *
          ((2 : ℝ) ^ (Module.finrank ℤ E.«Point») * ‖L (1 + (2 : ℂ)⁻¹ ^ (n + 1))‖) :=
        mul_le_mul_of_nonneg_left ha hD0
    _ = ((2 : ℝ) ^ (Module.finrank ℤ E.«Point») *
          (Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ n) : E.«Point» →+ E.«Point»).range) : ℝ)) *
          ‖L (1 + (2 : ℂ)⁻¹ ^ (n + 1))‖ := by ring
    _ ≤ (Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : E.«Point» →+ E.«Point»).range) : ℝ) *
          ‖L (1 + (2 : ℂ)⁻¹ ^ (n + 1))‖ :=
        mul_le_mul_of_nonneg_right hd hL0

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R2
