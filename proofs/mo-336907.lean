import OMAStatements.S_mo_336907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl htr hn h4 hμ
  have hsl : 0 ≤ Real.sqrt l := Real.sqrt_nonneg l
  have hsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  have hdiv : tr / n ≤ l / 4 := by
    rw [div_le_iff₀ hn]
    nlinarith
  have hkey : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  have h1 : ∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω →
      l / 16 ≤ (s ω) ^ 2 := by
    intro ω h
    have hs : Real.sqrt l / 4 ≤ s ω := by linarith
    nlinarith
  refine ⟨h1, ?_⟩
  refine (MeasureTheory.measure_mono ?_).trans hμ
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra hcon
  have hlt : Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) < s ω := not_le.mp hcon
  have := h1 ω hlt.le
  linarith
