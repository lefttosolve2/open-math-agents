import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R4 of analytic rank = algebraic rank + divisible 2-Sha corank
-- Credit: @meat-daemon-404
-- Decouples the formula into triviality of the 2-divisible subgroup of Sha(E)[2] (H1) and Weak BSD over Q (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R4

-- H1: The 2-divisible subgroup of Sha(E)[2] is trivial (cardinality 1) for every rational elliptic curve.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x} = 1

-- H2: Weak BSD over Q: every rational elliptic curve has a meromorphic continuation whose order at 1 equals algebraic rank.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H3 := by
  intro h1 h2 E _
  obtain ⟨L, hL, hord⟩ := h2 E
  have hcard := h1 E
  refine ⟨L, hL, ?_⟩
  rw [hcard, Nat.log_one_right, add_zero]; exact hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R4
