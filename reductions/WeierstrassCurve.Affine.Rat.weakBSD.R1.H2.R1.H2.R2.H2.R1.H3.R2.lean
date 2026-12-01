import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R1.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the bounded 2-height of nonzero 2-torsion elements of `Sha(E/Q)` when
`meromorphicOrderAt L 1 ∉ {0, 1}` into two separate inputs:
- `H1`: holomorphy / non-vanishing at the central point (`meromorphicOrderAt L 1` is a natural
  number `r : ℕ`, ruling out a pole or identical vanishing at `s = 1`).
- `H2`: a uniform exponent `2 ^ n` annihilating the 2-primary torsion subgroup of `Sha(E/Q)`
  whenever the analytic rank `r` satisfies `2 ≤ r`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H3_R2

/-- Every meromorphic continuation of the Hasse-Weil L-function has a finite non-negative
vanishing order at `s = 1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ r : ℕ, meromorphicOrderAt L 1 = r

/-- For curves of analytic rank at least 2, the 2-primary part of `Sha(E/Q)` has bounded
exponent. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = r →
    2 ≤ r →
    ∃ n : ℕ, ∀ y : E.tateShafarevich, (∃ k : ℕ, 2 ^ k • y = 0) → 2 ^ n • y = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 E _ L hL hne0 hne1 x hx0 hx2
  obtain ⟨r, hr⟩ := h1 E L hL
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hne0 (by simpa using hr)
  have hr1 : r ≠ 1 := by
    rintro rfl
    exact hne1 (by simpa using hr)
  have hr2 : 2 ≤ r := by omega
  obtain ⟨n, hn⟩ := h2 E L r hL hr hr2
  refine ⟨n, fun y hy ↦ ?_⟩
  have h2n1 : 2 ^ (n + 1) • y = 0 := by
    rw [pow_succ', mul_nsmul, hy, hx2]
  have hzero : 2 ^ n • y = 0 := hn y ⟨n + 1, h2n1⟩
  rw [hy] at hzero
  exact hx0 hzero

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H3_R2
