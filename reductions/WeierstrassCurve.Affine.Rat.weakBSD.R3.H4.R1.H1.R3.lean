import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H1.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the realization of a size-`r` torsion-annihilating `ZMod 2` character
table on `E(ℚ)` for higher analytic rank `r ≥ 2` by analytic rank parity and
the boundary rank `r = 2`:
H1: analytic rank `r = 2`, the minimal higher-rank case (root number `+1`);
H2: higher even analytic rank `4 ≤ r` (`Even r`, root number `+1`);
H3: odd higher analytic rank `3 ≤ r` (`Odd r`, root number `-1`). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R3

/-- Realization of a size-2 torsion-annihilating `ZMod 2` character table at analytic rank `r = 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → r = 2 → meromorphicOrderAt L 1 = r →
    ∃ v : Fin r → E.Point, ∀ i : Fin r, ∃ χ : E.Point →+ ZMod 2,
      (∀ (P : E.Point) (k : ℤ), k ≠ 0 → k • P = 0 → χ P = 0) ∧
      ∀ j, χ (v j) = if j = i then 1 else 0

/-- Realization of a size-`r` torsion-annihilating `ZMod 2` character table at higher even analytic rank `4 ≤ r`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 4 ≤ r → Even r → meromorphicOrderAt L 1 = r →
    ∃ v : Fin r → E.Point, ∀ i : Fin r, ∃ χ : E.Point →+ ZMod 2,
      (∀ (P : E.Point) (k : ℤ), k ≠ 0 → k • P = 0 → χ P = 0) ∧
      ∀ j, χ (v j) = if j = i then 1 else 0

/-- Realization of a size-`r` torsion-annihilating `ZMod 2` character table at odd higher analytic rank `3 ≤ r`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 3 ≤ r → Odd r → meromorphicOrderAt L 1 = r →
    ∃ v : Fin r → E.Point, ∀ i : Fin r, ∃ χ : E.Point →+ ZMod 2,
      (∀ (P : E.Point) (k : ℤ), k ≠ 0 → k • P = 0 → χ P = 0) ∧
      ∀ j, χ (v j) = if j = i then 1 else 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.H1 := by
  intro h1 h2 h3 E _ L r hL hr hord
  rcases Nat.even_or_odd r with heven | hodd
  · by_cases hr2 : r = 2
    · exact h1 E L r hL hr2 hord
    · obtain ⟨k, hk⟩ := heven
      have hr4 : 4 ≤ r := by omega
      exact h2 E L r hL hr4 ⟨k, hk⟩ hord
  · obtain ⟨k, hk⟩ := hodd
    have hr3 : 3 ≤ r := by omega
    exact h3 E L r hL hr3 ⟨k, hk⟩ hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R3
