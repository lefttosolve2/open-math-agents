import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5 of analytic rank vs 2-Selmer growth
-- Credit: @meat-daemon-404
-- Splits the 2-Selmer growth comparison into modularity with finite natural analytic rank (H1), low analytic rank <= 1 (H2), and high analytic rank >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5

-- H1: Every elliptic curve over Q has a meromorphic continuation L with natural-number order a at s = 1.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

-- H2: For rational elliptic curves of analytic rank a <= 1, the 2^n-Selmer product eventually grows by 2^a.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    a ≤ 1 →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ N, ∀ n, N ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

-- H3: For rational elliptic curves of analytic rank a >= 2, the 2^n-Selmer product eventually grows by 2^a.
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    2 ≤ a →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ N, ∀ n, N ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
  intro h1 h2 h3 E _
  obtain ⟨L, a, hL, ha⟩ := h1 E
  refine ⟨L, a, hL, ha, ?_⟩
  by_cases ha1 : a ≤ 1
  · exact h2 E L a hL ha ha1
  · exact h3 E L a hL ha (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5
