import OMAReductions.R_Green76_green_76_variants_exists_constant_R1_H1_R1
import Mathlib

/-!
# Green76.green_76.variants.exists_constant.R1.H1.R1.H1: the natural-number form gives c < 1

Take c = m / (m + 1): it is below 1, and (m + 1) * #A' <= m * #A gives #A' <= c * #A after
casting to the reals and dividing by m + 1.
-/

open scoped Finset in
theorem OMA.solution : OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R1.H1 := by
  rintro ⟨m, k, h⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨(m : ℝ) / ((m : ℝ) + 1), ?_, k, fun A => ?_⟩
  · rw [div_lt_one hm]; linarith
  · obtain ⟨A', h1, h2⟩ := h A
    refine ⟨A', ?_, h2⟩
    have h3 : ((m : ℝ) + 1) * (#A' : ℝ) ≤ (m : ℝ) * (#A : ℝ) := by exact_mod_cast h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
