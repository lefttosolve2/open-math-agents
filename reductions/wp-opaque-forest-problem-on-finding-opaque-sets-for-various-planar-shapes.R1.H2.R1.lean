import OMAReductions.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1

-- Reduction wp-opaque-forest-problem-on-finding-opaque-sets-for-various-planar-shapes.R1.H2.R1 of step wp-opaque-forest-problem-on-finding-opaque-sets-for-various-planar-shapes.R1.H2
-- Credit: @para1lel

open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal

namespace OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H2_R1

/-- Closing each arc by its endpoint chord yields a four-unit projection budget. -/
def H1 : Prop := ∀ c : ℕ → Arc, (∀ i, Continuous (c i)) → Opaque (⋃ i, Set.range (c i)) →
  (4 : ℝ≥0∞) ≤ totalLength c + ∑' i, ENNReal.ofReal
    (max |c i 1 0 - c i 0 0| |c i 1 1 - c i 0 1|)

/-- Only barriers with a large sum of endpoint displacements remain. -/
def H2 : Prop := ∀ c : ℕ → Arc, (∀ i, Continuous (c i)) → totalLength c < ⊤ →
  Opaque (⋃ i, Set.range (c i)) → ¬ IsConnected (⋃ i, Set.range (c i)) →
  ENNReal.ofReal (4 - (Real.sqrt 2 + Real.sqrt 6 / 2)) <
    ∑' i, ENNReal.ofReal (max |c i 1 0 - c i 0 0| |c i 1 1 - c i 0 1|) →
  ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ totalLength c

theorem main : H1 → H2 → OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1.H2 := by
  intro h1 h2 c hc hf _ ho _ hd
  let C := Real.sqrt 2 + Real.sqrt 6 / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC4 : C ≤ 4 := by
    dsimp [C]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),
      sq_nonneg (Real.sqrt 2 - 2), Real.sqrt_nonneg 2, Real.sqrt_nonneg 6]
  by_contra! h
  apply h.not_ge
  apply h2 c hc hf ho hd
  by_contra! hsmall
  have hbudget := (h1 c hc ho).trans (add_le_add le_rfl hsmall)
  change totalLength c < ENNReal.ofReal C at h
  have hstrict := ENNReal.add_lt_add_right (ENNReal.ofReal_ne_top (r := 4-C)) h
  rw [← ENNReal.ofReal_add hC (sub_nonneg.mpr hC4)] at hstrict
  have hsum : C + (4-C) = 4 := by ring
  rw [hsum] at hstrict
  norm_num at hstrict
  exact hstrict.not_ge hbudget

end OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H2_R1
