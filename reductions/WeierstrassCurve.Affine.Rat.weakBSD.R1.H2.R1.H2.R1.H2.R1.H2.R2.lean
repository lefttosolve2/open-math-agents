import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the higher-rank Mordell-Weil quotient lower bound (`2 ≤ a`) into:
- `H1`: The critical analytic rank `a = 2` boundary case.
- `H2`: Higher analytic ranks `3 ≤ a`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-- Surjective free abelian quotient of rank 2 when the analytic order at `s = 1` equals 2. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → a = 2 →
    ∃ f : E.Point →+ (Fin a → ℤ), Function.Surjective f

/-- Surjective free abelian quotient of rank `a` when the analytic order at `s = 1` is at least 3. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 3 ≤ a →
    ∃ f : E.Point →+ (Fin a → ℤ), Function.Surjective f

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 E _ L a hL ha hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · exact h1 E L a hL ha heq.symm
  · exact h2 E L a hL ha hlt

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H2_R2
