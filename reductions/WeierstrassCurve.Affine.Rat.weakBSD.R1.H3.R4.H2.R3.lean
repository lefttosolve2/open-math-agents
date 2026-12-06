import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R3 of logarithmic 2-Selmer subsequence growth
-- Credit: @meat-daemon-404
-- Splits logarithmic 2-Selmer growth into natural analytic rank existence (H1), low analytic rank <= 1 (H2), and higher analytic rank >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3

open Filter Topology

-- H1: Every rational elliptic curve has a meromorphic continuation L with natural-number order a at s = 1.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

-- H2: Logarithmic 2-Selmer subsequence growth for rational elliptic curves of analytic rank a <= 1.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → a ≤ 1 →
    let X := fun n : ℕ =>
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ => Real.log (X (u n)) / u n) atTop (𝓝 ((a : ℝ) * Real.log 2))

-- H3: Logarithmic 2-Selmer subsequence growth for rational elliptic curves of analytic rank a >= 2.
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    let X := fun n : ℕ =>
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ => Real.log (X (u n)) / u n) atTop (𝓝 ((a : ℝ) * Real.log 2))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4.H2 := by
  intro h1 h2 h3 E _
  obtain ⟨L, a, hL, ha⟩ := h1 E
  by_cases ha1 : a ≤ 1
  · obtain ⟨u, hu, hlim⟩ := h2 E L a hL ha ha1
    exact ⟨L, a, u, hL, ha, hu, hlim⟩
  · obtain ⟨u, hu, hlim⟩ := h3 E L a hL ha (by omega)
    exact ⟨L, a, u, hL, ha, hu, hlim⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3
