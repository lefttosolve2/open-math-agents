import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1 split into A = 0 (Mordell j = 0 family) vs A != 0
-- Credit: @meat-daemon-404
-- Splits non-2-torsion Selmer growth into Mordell curves A = 0 (H1) and A != 0 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators

-- H1: Mordell curves A = 0 (y^2 = x^3 + B).
def H1 : Prop :=
  ∀ A B : ℤ, A = 0 → 4*A^3+27*B^2 ≠ 0 →
  (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
  (∀ r : ℤ, r^3+A*r+B ≠ 0) →
  let W : WeierstrassCurve.Affine ℚ := (⟨0,0,0,(A:ℚ),(B:ℚ)⟩ : WeierstrassCurve.Affine ℚ)
  let X := fun (W : WeierstrassCurve.Affine ℚ) (n : ℕ) ↦
    Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
      Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
  ∃ (L : ℂ → ℂ) (d : ℕ) (u : ℕ → ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧ Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (X W (u n)) / u n) atTop (𝓝 ((d:ℝ)*Real.log 2))

-- H2: General short Weierstrass curves with A != 0.
def H2 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → 4*A^3+27*B^2 ≠ 0 →
  (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
  (∀ r : ℤ, r^3+A*r+B ≠ 0) →
  let W : WeierstrassCurve.Affine ℚ := (⟨0,0,0,(A:ℚ),(B:ℚ)⟩ : WeierstrassCurve.Affine ℚ)
  let X := fun (W : WeierstrassCurve.Affine ℚ) (n : ℕ) ↦
    Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
      Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
  ∃ (L : ℂ → ℂ) (d : ℕ) (u : ℕ → ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧ Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (X W (u n)) / u n) atTop (𝓝 ((d:ℝ)*Real.log 2))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2.H1 := by
  intro h1 h2 A B hΔ
  by_cases hA : A = 0
  · exact h1 A B hA hΔ
  · exact h2 A B hA hΔ

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1
