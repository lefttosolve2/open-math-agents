import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R2 of higher-rank Taylor vanishing over Q
-- Credit: @meat-daemon-404
-- Factors j < rank Taylor vanishing into the j = 2 second-derivative vanishing (H1) and higher derivatives j >= 3 (H2), using the j < 2 hypothesis directly.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R2

open Filter
open scoped BigOperators Topology

-- H1: Vanishing of the 2nd derivative Taylor approximant T 2 K -> 0 when algebraic rank >= 3.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    2 < Module.finrank ℤ E.Point →
    Tendsto (T 2) atTop (𝓝 0)

-- H2: Vanishing of higher derivative Taylor approximants T j K -> 0 for 3 <= j < rank.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j, 3 ≤ j → j < Module.finrank ℤ E.Point → Tendsto (T j) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H2 := by
  intro h1 h2 E _ a T hlt2 j hj
  by_cases hj2 : j < 2
  · exact hlt2 j hj2
  by_cases hjeq2 : j = 2
  · subst hjeq2; exact h1 E hlt2 hj
  exact h2 E hlt2 j (by omega) hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R2
