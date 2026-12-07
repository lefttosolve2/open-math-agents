import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R4 of recurring positive Taylor gap up to rank over Q
-- Credit: @meat-daemon-404
-- Splits the recurring positive gap among finite Taylor approximants T j K (j <= rank) into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R4

open Filter
open scoped BigOperators Topology

-- H1: Positive recurring gap among finite Taylor approximants up to rank for CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ K in atTop, ∃ j ≤ Module.finrank ℤ E.Point, ε ≤ ‖T j K‖

-- H2: Positive recurring gap among finite Taylor approximants up to rank for generic j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ K in atTop, ∃ j ≤ Module.finrank ℤ E.Point, ε ≤ ‖T j K‖

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H3 := by
  intro h1 h2 E _ a T hlt2
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0) hlt2
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728) hlt2
  exact h2 E hj0 hj1728 hlt2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R4
