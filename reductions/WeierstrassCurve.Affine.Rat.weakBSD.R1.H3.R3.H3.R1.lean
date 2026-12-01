import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R3.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R3.H3
-- Credit: @LiJiaHua1024
--
-- Splits coarse 2-descent asymptotic comparability (D n * s n = Theta(2^(a * n))) by analytic rank:
-- H1: Analytic rank a = 0 (uniform boundedness of 2^n-quotient and 2^n-torsion product).
-- H2: Analytic rank a = 1 (Theta(2^n) growth via Gross-Zagier and Kolyvagin).
-- H3: Higher analytic rank a >= 2 (Theta(2^(a * n)) growth).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H3_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    a = 0 →
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ C M : ℕ, ∀ n : ℕ, M ≤ n →
      D n * s n ≤ C * 2 ^ (a * n) ∧ 2 ^ (a * n) ≤ C * (D n * s n)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    a = 1 →
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ C M : ℕ, ∀ n : ℕ, M ≤ n →
      D n * s n ≤ C * 2 ^ (a * n) ∧ 2 ^ (a * n) ≤ C * (D n * s n)

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    2 ≤ a →
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ C M : ℕ, ∀ n : ℕ, M ≤ n →
      D n * s n ≤ C * 2 ^ (a * n) ∧ 2 ^ (a * n) ≤ C * (D n * s n)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3.H3 := by
  intro h1 h2 h3 E _ L a hL hord
  by_cases ha0 : a = 0
  · exact h1 E L a ha0 hL hord
  · by_cases ha1 : a = 1
    · exact h2 E L a ha1 hL hord
    · exact h3 E L a (by omega) hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H3_R1
