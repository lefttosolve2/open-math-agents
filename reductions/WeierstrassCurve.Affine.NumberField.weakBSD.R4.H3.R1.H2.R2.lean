import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2.R2 of dyadic ratio upper bound over number fields
-- Credit: @meat-daemon-404
-- Factors the dyadic ratio upper bound 2^rank * ||L(z_{n+1})||/||L(z_n)|| <= 3 into finite analytic rank >= algebraic rank (H1) and a complex-analytic dyadic ratio lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R2

open Filter

-- H1: Analytic rank at s = 1 is finite and at least algebraic rank over number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧ (Module.finrank ℤ E.Point : ℤ) ≤ m

-- H2: Complex-analytic dyadic ratio lemma: meromorphic order m >= r at 1 implies 2^r * ||L(1 + 2^{-(n+1)})|| / ||L(1 + 2^{-n})|| <= 3 frequently.
def H2 : Prop :=
  ∀ (L : ℂ → ℂ) (r : ℕ) (m : ℤ),
    MeromorphicAt L 1 →
    meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    (r : ℤ) ≤ m →
    let z := fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (2 : ℝ) ^ r * (‖L (z (n + 1))‖ / ‖L (z n)‖) ≤ 3

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨m, hm, hge⟩ := h1 K E L hL
  exact h2 L (Module.finrank ℤ E.Point) m (hL.1 1) hm hge

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R2
