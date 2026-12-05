import OMAStatements.S_mo_336907

-- Problem: mo-336907
-- Upstream: formal-conjectures statements/mo-336907.lean (declaration OMA.S_mo_336907.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sqrt(tr/n) <= sqrt(l)/2 from 4 tr <= n l, so the threshold is at least sqrt(l)/4 > 0; squares compare, and the bad event is contained in the assumed one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl htr hn h4 hμ
  have hsl : 0 ≤ Real.sqrt l := Real.sqrt_nonneg l
  have slpos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have hsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  have htn : tr / n ≤ l / 4 := by
    rw [div_le_iff₀ hn, show l / 4 * n = n * l / 4 by ring]; linarith
  have key : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    calc Real.sqrt (tr / n) ≤ Real.sqrt ((Real.sqrt l / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [div_pow, hsq]; linarith)
      _ = Real.sqrt l / 2 := Real.sqrt_sq (by positivity)
  have thr : Real.sqrt l / 4 ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) := by linarith
  refine ⟨fun ω h => ?_, le_trans (MeasureTheory.measure_mono ?_) hμ⟩
  · have h1 : Real.sqrt l / 4 ≤ s ω := thr.trans h
    nlinarith [mul_le_mul h1 h1 (by positivity) (by linarith)]
  · intro ω hω
    change s ω ^ 2 < l / 16 at hω
    change s ω ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n)
    by_contra hc0
    have hc := lt_of_not_ge hc0
    have h1 : Real.sqrt l / 4 < s ω := lt_of_le_of_lt thr hc
    nlinarith [mul_lt_mul'' h1 h1 (by positivity) (by positivity)]
