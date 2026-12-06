import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R4 of finite natural-order Hasse-Weil continuation over Q
-- Credit: @meat-daemon-404
-- Factors finite natural-number order at s = 1 into entire analytic continuation (H1, Wiles-BCDT) and non-identical vanishing near s = 1 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R4

open HasseWeil

-- H1: Every elliptic curve over Q has an entire analytic continuation L(E, s) (Wiles, BCDT).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasAnalyticContinuation E L

-- H2: An entire analytic continuation L(E, s) is not identically zero near s = 1.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasAnalyticContinuation E L → meromorphicOrderAt L 1 ≠ ⊤

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H1 := by
  intro h1 h2 E _
  obtain ⟨L, hL⟩ := h1 E
  have hne : meromorphicOrderAt L 1 ≠ ⊤ := h2 E L hL
  have hnonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1 :=
    (hL.1 1).meromorphicOrderAt_nonneg
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨m, hm⟩
  have hm0 : 0 ≤ m := by
    rw [← hm] at hnonneg
    exact_mod_cast hnonneg
  refine ⟨L, m.toNat, hL.hasMeromorphicContinuation, ?_⟩
  rw [← hm]
  have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
  exact_mod_cast hcast.symm

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R4
