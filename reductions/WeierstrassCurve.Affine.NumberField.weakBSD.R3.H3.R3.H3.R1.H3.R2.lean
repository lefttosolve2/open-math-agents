import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H3.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the dyadic lower comparison for elliptic curves of analytic order at least 2 by the
exact central vanishing order `meromorphicOrderAt L 1`:
- Degenerate branch (`meromorphicOrderAt L 1 = ⊤`): discharged directly in `main`, since
  `L` vanishes on a punctured neighborhood of `1` and `z_n = 1 + 2^(-n) → 1` within `{1}ᶜ`.
- `H1`: exact analytic rank 2 (`meromorphicOrderAt L 1 = 2`).
- `H2`: higher finite analytic rank (`meromorphicOrderAt L 1 = m` with `3 ≤ m`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H3_R2

open Filter Set
open scoped Topology

/-- Dyadic lower comparison at exact analytic rank 2 over every number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (2 : WithTop ℤ) →
    let D (n : ℕ) := Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ n) : E.«Point» →+ E.«Point»).range)
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (3 / 4 : ℝ) * (D n : ℝ) * ‖L (z n)‖ ≤ (D (n + 1) : ℝ) * ‖L (z (n + 1))‖

/-- Dyadic lower comparison at finite analytic rank at least 3 over every number field `K`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, (3 : ℤ) ≤ m →
    meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    let D (n : ℕ) := Nat.card (E.«Point» ⧸ (nsmulAddMonoidHom (2 ^ n) : E.«Point» →+ E.«Point»).range)
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (3 / 4 : ℝ) * (D n : ℝ) * ‖L (z n)‖ ≤ (D (n + 1) : ℝ) * ‖L (z (n + 1))‖

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.H3 := by
  intro h1 h2 K _ _ _ E _ L hL hge2
  cases hm : meromorphicOrderAt L 1 with
  | top =>
    dsimp only
    have hzero : ∀ᶠ n in atTop, L (1 + (2 : ℂ)⁻¹ ^ n) = 0 :=
      OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.dyadic_sample_tendsto.eventually
        (meromorphicOrderAt_eq_top_iff.«mp» hm)
    have hzero1 : ∀ᶠ n in atTop, L (1 + (2 : ℂ)⁻¹ ^ (n + 1)) = 0 :=
      (tendsto_add_atTop_nat 1).eventually hzero
    exact (hzero.and hzero1).frequently.mono fun n ⟨hn0, hn1⟩ => by
      rw [hn0, hn1]
      simp
  | coe m =>
    have hm2 : (2 : ℤ) ≤ m := by
      rw [hm] at hge2
      exact WithTop.coe_le_coe.«mp» hge2
    by_cases h2eq : m = 2
    · subst h2eq
      exact h1 K E L hL hm
    · have hm3 : (3 : ℤ) ≤ m := by omega
      exact h2 K E L hL m hm3 hm

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H3_R2
