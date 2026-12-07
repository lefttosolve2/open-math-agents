import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H2.R2 of analytic rank <= rank + corank(Sha[p^inf])
-- Credit: @meat-daemon-404
-- Splits the p-Selmer corank inequality into analytic rank 1 (H1) and higher analytic rank n >= 2 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R2

open WeierstrassCurve

-- H1: Analytic rank 1 is bounded by algebraic rank plus p-divisible Sha[p] corank.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → ∀ (p : ℕ), p.Prime →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ) →
    1 ≤ Module.finrank ℤ E.Point + Nat.log p
      (Nat.card {x : E.tateShafarevich // p • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (p ^ j : ℕ) • y = x})

-- H2: Higher analytic rank n >= 2 is bounded by algebraic rank plus p-divisible Sha[p] corank.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → ∀ (p : ℕ), p.Prime →
    ∀ n : ℕ, 2 ≤ n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
    n ≤ Module.finrank ℤ E.Point + Nat.log p
      (Nat.card {x : E.tateShafarevich // p • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (p ^ j : ℕ) • y = x})

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL p hp n hn hord
  by_cases hn1 : n = 1
  · subst hn1; exact h1 K E L hL p hp hord
  exact h2 K E L hL p hp n (by omega) hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R2
