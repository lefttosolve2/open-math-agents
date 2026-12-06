import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R4 of higher analytic rank n >= 2 => algebraic rank n over Q
-- Credit: @meat-daemon-404
-- Splits higher-rank Weak BSD into constructing n independent points (lower bound, H1) and Selmer/Euler-system upper bound (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R4

-- H1: Lower bound for higher analytic rank n >= 2: n <= rank(E(Q)).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (n : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ n → meromorphicOrderAt L 1 = n →
      n ≤ Module.finrank ℤ E.Point

-- H2: Upper bound for higher analytic rank n >= 2: rank(E(Q)) <= n.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (n : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ n → meromorphicOrderAt L 1 = n →
      Module.finrank ℤ E.Point ≤ n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H4 := by
  intro h1 h2 E _ L n hL hn hord
  have hge := h1 E L n hL hn hord
  have hle := h2 E L n hL hn hord
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R4
