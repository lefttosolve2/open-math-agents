import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3
import Mathlib

-- Scratch proof for Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H2
-- Cauchy condensation test with inverse-square majorant.

namespace Scratch37515H2

open Filter

theorem cauchy_condensation_inv_sq :
    ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → Antitone f →
      (∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ m * f (2 ^ m) ≤ 1 / ((m : ℝ) + 1) ^ 2) → Summable f := by
  intro f hf_nn hf_anti hcond
  rw [← summable_condensed_iff_of_nonneg hf_nn (fun _ _ _ h => hf_anti h)]
  have hsq : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun m : ℕ => ((m : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have h2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    refine h2.congr (fun m => ?_)
    push_cast
    rw [one_div, show ((m : ℝ) + 1) ^ (2 : ℝ) = ((m : ℝ) + 1) ^ 2 by norm_cast]
  refine Summable.of_norm_bounded_eventually_nat hsq ?_
  filter_upwards [hcond] with m hm
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn _))]
  exact hm

end Scratch37515H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H2 := Scratch37515H2.cauchy_condensation_inv_sq
