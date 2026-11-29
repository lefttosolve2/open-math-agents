import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2
-- Credit: @Wrosoly
--
-- Analytic-rank case split.
-- H1 is existence of a meromorphic continuation of the elliptic L-series (over ℚ this is
--    the modularity theorem, but it is not yet available as a proved Mathlib theorem here).
-- H2 is the low analytic-order case, ord_{s=1} L(E,s) ≤ 1.  This is the Gross-Zagier/Kolyvagin
--    side of the problem, where finiteness of Sha is expected to supply the stabilization.
-- H3 is the complementary high analytic-order case, ord_{s=1} L(E,s) > 1.  This is the genuinely
--    open side.  The main proof is only the classical dichotomy between the two cases.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≤ 1 →
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ N, ∀ n, N ≤ n → s n ≠ 0 ∧ s (n + 1) = s n

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ¬ meromorphicOrderAt L 1 ≤ 1 →
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ N, ∀ n, N ≤ n → s n ≠ 0 ∧ s (n + 1) = s n

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H2 := by
  intro hcont hlow hhigh E hE
  haveI := hE
  obtain ⟨L, hL⟩ := hcont E
  by_cases hle : meromorphicOrderAt L 1 ≤ 1
  · exact hlow E L hL hle
  · exact hhigh E L hL hle

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2
