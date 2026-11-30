import OMAReductions.R_Green40_green_40_R2

/-! An eventual integer lower bound gives divergence of the covering density. -/

open Filter Topology
open scoped ENNReal

theorem OMA.solution : OMA.R_Green40_green_40_R2.H1 := by
  intro h
  apply ENNReal.tendsto_nhds_top
  intro m
  obtain ⟨R, hR⟩ := h (m + 1)
  refine eventually_atTop.mpr ⟨R, fun r hr => ?_⟩
  obtain ⟨N, hN⟩ := hR r hr
  have hdensity : ∀ᶠ n in atTop, ((m + 1 : ℕ) : ℝ≥0∞) ≤ Green40.minDensity n r := by
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    unfold Green40.minDensity
    refine le_iInf₂ fun V hV => ?_
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).mpr
    exact_mod_cast hN n hn V hV
  have hf : ((m + 1 : ℕ) : ℝ≥0∞) ≤ Green40.f r :=
    le_liminf_of_le (by isBoundedDefault) hdensity
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hf
