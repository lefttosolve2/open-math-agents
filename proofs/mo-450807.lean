import OMAStatements.S_mo_450807
import Mathlib

/-!
(a) A monotone ℚ-linear map agrees with `x ↦ x * f 1` on rationals; density of the rationals
and monotonicity then force equality everywhere.
(b) `√2` is not in the ℚ-span of `1`, so some ℚ-linear functional `φ` kills that span but not
`√2`; then `id` and `id + φ` agree on rationals but differ at `√2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  refine ⟨fun f hf x => ?_, ?_⟩
  · have hq : ∀ q : ℚ, f (q : ℝ) = (q : ℝ) * f 1 := by
      intro q
      calc f (q : ℝ) = f (q • (1 : ℝ)) := by rw [Rat.smul_one_eq_cast]
        _ = q • f 1 := map_smul f q 1
        _ = (q : ℝ) * f 1 := Rat.smul_def q (f 1)
    have h01 : 0 ≤ f 1 := by
      have := hf (zero_le_one : (0 : ℝ) ≤ 1)
      rwa [map_zero] at this
    rcases lt_trichotomy (f x) (x * f 1) with h | h | h
    · exfalso
      rcases h01.eq_or_lt with h1 | h1
      · rw [← h1, mul_zero] at h
        obtain ⟨q, hq1⟩ := exists_rat_lt x
        have := hf hq1.le
        rw [hq q, ← h1, mul_zero] at this
        linarith
      · have hx : f x / f 1 < x := (div_lt_iff₀ h1).2 h
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx
        have h2 := hf hq2.le
        rw [hq q] at h2
        have h3 := (div_lt_iff₀ h1).1 hq1
        linarith
    · exact h
    · exfalso
      rcases h01.eq_or_lt with h1 | h1
      · rw [← h1, mul_zero] at h
        obtain ⟨q, hq1⟩ := exists_rat_gt x
        have := hf hq1.le
        rw [hq q, ← h1, mul_zero] at this
        linarith
      · have hx : x < f x / f 1 := (lt_div_iff₀ h1).2 h
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx
        have h2 := hf hq1.le
        rw [hq q] at h2
        have h3 := (lt_div_iff₀ h1).1 hq2
        linarith
  · have hns : Real.sqrt 2 ∉ Submodule.span ℚ {(1 : ℝ)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨q, hq⟩
      rw [Rat.smul_one_eq_cast] at hq
      exact irrational_sqrt_two (Set.mem_range.2 ⟨q, hq⟩)
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hns inferInstance
    refine ⟨LinearMap.id, LinearMap.id + (Algebra.linearMap ℚ ℝ).comp φ, fun q => ?_, ?_⟩
    · have hmem : (q : ℝ) ∈ Submodule.span ℚ {(1 : ℝ)} :=
        Submodule.mem_span_singleton.2 ⟨q, Rat.smul_one_eq_cast ℝ q⟩
      have h0 : φ (q : ℝ) = 0 := by
        have := Submodule.mem_map_of_mem (f := φ) hmem
        rw [hmap] at this
        exact (Submodule.mem_bot ℚ).1 this
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, h0, map_zero,
        add_zero]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Algebra.linearMap_apply]
      intro h
      apply hφ
      exact (algebraMap ℚ ℝ).injective (by rw [map_zero]; linarith)
