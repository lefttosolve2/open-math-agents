import OMAStatements.S_mo_450807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  refine ⟨?_, ?_⟩
  · intro f hf x
    have hq : ∀ q : ℚ, f (q : ℝ) = (q : ℝ) * f 1 := by
      intro q
      have h := map_smul f q (1 : ℝ)
      simpa [Rat.smul_def] using h
    have h1 : 0 ≤ f 1 := by
      have := hf (zero_le_one : (0 : ℝ) ≤ 1)
      simpa using this
    rcases h1.eq_or_lt with h0 | hpos
    · obtain ⟨q, hq1⟩ := exists_rat_lt x
      obtain ⟨r, hr1⟩ := exists_rat_gt x
      have ha := hf hq1.le
      have hb := hf hr1.le
      rw [hq q, ← h0, mul_zero] at ha
      rw [hq r, ← h0, mul_zero] at hb
      rw [← h0, mul_zero]
      exact le_antisymm hb ha
    · apply le_antisymm
      · by_contra hcon
        push_neg at hcon
        have hlt : x < f x / f 1 := by
          rw [lt_div_iff₀ hpos]
          exact hcon
        obtain ⟨r, hxr, hr⟩ := exists_rat_btwn hlt
        have hb := hf hxr.le
        rw [hq r] at hb
        rw [lt_div_iff₀ hpos] at hr
        linarith
      · by_contra hcon
        push_neg at hcon
        have hlt : f x / f 1 < x := by
          rw [div_lt_iff₀ hpos]
          exact hcon
        obtain ⟨r, hr, hrx⟩ := exists_rat_btwn hlt
        have hb := hf hrx.le
        rw [hq r] at hb
        rw [div_lt_iff₀ hpos] at hr
        linarith
  · have hnot : Real.sqrt 2 ∉ Submodule.span ℚ ({1} : Set ℝ) := by
      intro hmem
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      apply irrational_sqrt_two
      refine ⟨q, ?_⟩
      rw [← hq, Rat.smul_def, mul_one]
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hφ1 : φ 1 = 0 := by
      have hmem : (1 : ℝ) ∈ Submodule.span ℚ ({1} : Set ℝ) :=
        Submodule.subset_span rfl
      exact hker hmem
    refine ⟨LinearMap.id,
      LinearMap.id + (LinearMap.toSpanSingleton ℚ ℝ 1).comp φ, ?_, ?_⟩
    · intro q
      have hz : φ (q : ℝ) = 0 := by
        have h := map_smul φ q (1 : ℝ)
        rw [hφ1] at h
        simpa [Rat.smul_def] using h
      simp [hz]
    · simpa using hφ
