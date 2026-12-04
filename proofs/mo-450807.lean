import OMAStatements.S_mo_450807
import Mathlib

theorem OMA.rat_eval (f : ℝ →ₗ[ℚ] ℝ) (q : ℚ) : f (q : ℝ) = (q : ℝ) * f 1 := by
  have h := f.map_smul q (1 : ℝ)
  rw [Rat.smul_def, mul_one, Rat.smul_def] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  refine ⟨?_, ?_⟩
  · intro f hf x
    have h0 : f 0 = 0 := map_zero f
    have hf1 : 0 ≤ f 1 := by
      have := hf (show (0:ℝ) ≤ 1 by norm_num)
      rw [h0] at this; exact this
    have up : ∀ q : ℚ, x < q → f x ≤ q * f 1 := by
      intro q hq
      rw [← OMA.rat_eval f q]; exact hf hq.le
    have lo : ∀ q : ℚ, (q:ℝ) < x → (q:ℝ) * f 1 ≤ f x := by
      intro q hq
      rw [← OMA.rat_eval f q]; exact hf hq.le
    rcases hf1.lt_or_eq with hpos | hzero
    · apply le_antisymm
      · by_contra hc
        push_neg at hc
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < f x / f 1 by
          rw [lt_div_iff₀ hpos]; exact hc)
        have := up q hq1
        rw [lt_div_iff₀ hpos] at hq2
        linarith
      · by_contra hc
        push_neg at hc
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f x / f 1 < x by
          rw [div_lt_iff₀ hpos]; exact hc)
        have := lo q hq2
        rw [div_lt_iff₀ hpos] at hq1
        linarith
    · rw [← hzero, mul_zero]
      obtain ⟨q, hq⟩ := exists_rat_gt x
      obtain ⟨r, hr⟩ := exists_rat_lt x
      have a := up q hq
      have b := lo r hr
      rw [← hzero, mul_zero] at a b
      linarith
  · let p : Submodule ℚ ℝ := Submodule.span ℚ {1}
    have hns : Real.sqrt 2 ∉ p := by
      intro h
      rw [Submodule.mem_span_singleton] at h
      obtain ⟨q, hq⟩ := h
      rw [Rat.smul_def, mul_one] at hq
      exact irrational_sqrt_two.ne_rat q hq.symm
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem hns
    refine ⟨(Algebra.linearMap ℚ ℝ).comp φ, 0, ?_, ?_⟩
    · intro q
      have hm : (q : ℝ) ∈ p := by
        rw [Submodule.mem_span_singleton]
        exact ⟨q, by rw [Rat.smul_def, mul_one]⟩
      have := hle hm
      rw [LinearMap.mem_ker] at this
      simp [this]
    · simpa using hφ
