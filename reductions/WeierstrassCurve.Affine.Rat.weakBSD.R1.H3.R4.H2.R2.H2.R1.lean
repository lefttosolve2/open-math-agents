import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H2.R1 split into a = 0 (CM j = 1728 family) vs a != 0
-- Credit: @meat-daemon-404
-- Splits 2-torsion family Selmer growth into a = 0 (H1) and a != 0 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H2_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators

-- H1: Symmetric CM family a = 0 (y^2 = x^3 + b x).
def H1 : Prop :=
  ∀ a b : ℤ, a = 0 → b ≠ 0 → a^2 ≠ 4*b →
  let W : WeierstrassCurve.Affine ℚ := (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
  let X := fun (W : WeierstrassCurve.Affine ℚ) (n : ℕ) ↦
    Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
      Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
  ∃ (L : ℂ → ℂ) (d : ℕ) (u : ℕ → ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧ Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (X W (u n)) / u n) atTop (𝓝 ((d:ℝ)*Real.log 2))

-- H2: General non-zero trace a != 0.
def H2 : Prop :=
  ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → a^2 ≠ 4*b →
  let W : WeierstrassCurve.Affine ℚ := (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve.Affine ℚ)
  let X := fun (W : WeierstrassCurve.Affine ℚ) (n : ℕ) ↦
    Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
      Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
  ∃ (L : ℂ → ℂ) (d : ℕ) (u : ℕ → ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧ Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (X W (u n)) / u n) atTop (𝓝 ((d:ℝ)*Real.log 2))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2.H2 := by
  intro h1 h2 a b hb hab
  by_cases ha : a = 0
  · exact h1 a b ha hb hab
  · exact h2 a b ha hb hab

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H2_R1
