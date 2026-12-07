import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R4 of finite-level 2^n Sha obstruction outside rank <= 1
-- Credit: @meat-daemon-404
-- Splits the finite-level 2^n divisibility obstruction on Sha[2^n] outside analytic rank <= 1 into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R4

-- H1: Finite-level 2^n obstruction on Sha[2^n] outside analytic rank <= 1 for j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    (¬ ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
    ∃ n : ℕ, ¬ 2 ^ n ∣ Nat.card {a : E.tateShafarevich // 2 ^ n • a = 0}

-- H2: Finite-level 2^n obstruction on Sha[2^n] outside analytic rank <= 1 for generic j.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    (¬ ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
    ∃ n : ℕ, ¬ 2 ^ n ∣ Nat.card {a : E.tateShafarevich // 2 ^ n • a = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 E _ hnot
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0) hnot
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728) hnot
  exact h2 E hj0 hj1728 hnot

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R4
