import OMAStatements.S_mo_81842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w ht hae hw hint
  have hexp : MeasureTheory.Integrable (fun x => Real.exp (-t) * w x) μ := hw.const_mul _
  constructor
  · rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono_ae hexp hint
    filter_upwards [hae] with x ⟨h0, h1, h2⟩
    apply mul_le_mul_of_nonneg_right _ h2
    exact Real.exp_le_exp.mpr (by linarith)
  · apply MeasureTheory.integral_mono_ae hint hw
    filter_upwards [hae] with x ⟨h0, h1, h2⟩
    have : Real.exp (-a x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
