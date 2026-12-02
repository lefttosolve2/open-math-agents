import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the `p`-Selmer corank upper bound on positive central vanishing order `n` into
dyadic descent (`p = 2`) and odd-prime descent (`p ≥ 3`):
- `H1`: 2-primary Selmer corank bound at `p = 2`.
- `H2`: odd-prime Selmer corank bound for primes `p ≥ 3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R2

/-- At the prime `2`, positive central order is bounded by rank plus 2-divisible Sha corank. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 0 < n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
    n ≤ Module.finrank ℤ E.«Point» + Nat.«log» 2
      (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x})

/-- For every odd prime `p ≥ 3`, positive central order is bounded by rank plus `p`-divisible Sha corank. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → ∀ (p : ℕ), p.«Prime» → 3 ≤ p →
    ∀ n : ℕ, 0 < n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
    n ≤ Module.finrank ℤ E.«Point» + Nat.«log» p
      (Nat.card {x : E.tateShafarevich // p • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (p ^ j : ℕ) • y = x})

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1.H2 := by
  intro htwo hodd K _ _ _ E _ L hL p hp n hn horder
  by_cases hp2 : p = 2
  · subst hp2
    exact htwo K E L hL n hn horder
  · have hp3 : 3 ≤ p := by
      have hge2 : 2 ≤ p := hp.two_le
      omega
    exact hodd K E L hL p hp hp3 n hn horder

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R2
