import OMAStatements.S_mo_336907

namespace OMA.P_mo_336907

open OMA.S_mo_336907 MeasureTheory
open scoped ENNReal

theorem solution : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Ω → ℝ) (l tr n : ℝ) (p : ℝ≥0∞),
    0 < l → 0 ≤ tr → 0 < n → 4 * tr ≤ n * l →
    μ {ω | s ω ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n)} ≤ p →
    (∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω → l / 16 ≤ (s ω) ^ 2) ∧
    μ {ω | (s ω) ^ 2 < l / 16} ≤ p := by
  intro Ω _ μ s l tr n p hl htr hn h4 hμ
  have htr_le : tr / n ≤ l / 4 := by
    rw [div_le_div_iff₀ hn (by norm_num)]
    linarith
  have hsqrt_le : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    have h1 := Real.sqrt_le_sqrt htr_le
    rw [Real.sqrt_div hl.le, show Real.sqrt 4 = 2 by norm_num] at h1
    exact h1
  have hthresh : Real.sqrt l / 4 ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) := by
    linarith
  have hpart1 : ∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω → l / 16 ≤ (s ω) ^ 2 := by
    intro ω hω
    have h1 : Real.sqrt l / 4 ≤ s ω := le_trans hthresh hω
    have hnn : 0 ≤ Real.sqrt l / 4 := div_nonneg (Real.sqrt_nonneg l) (by norm_num)
    have hsq : (Real.sqrt l / 4) ^ 2 ≤ (s ω) ^ 2 := by nlinarith
    rw [div_pow, Real.sq_sqrt hl.le] at hsq
    linarith
  refine ⟨hpart1, ?_⟩
  refine le_trans (measure_mono ?_) hμ
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra hgt
  push_neg at hgt
  linarith [hpart1 ω hgt.le]

end OMA.P_mo_336907

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := OMA.P_mo_336907.solution
