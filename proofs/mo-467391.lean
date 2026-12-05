import OMAStatements.S_mo_467391

open OMA.S_mo_467391

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  intro f
  constructor
  · intro ξ
    apply MeasureTheory.integral_eq_zero_of_ae
    have h : ({0}ᶜ : Set ℝ) ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton 0)
    filter_upwards [h] with x hx
    have hx' : x ≠ 0 := hx
    simp [f, hx']
  · intro hc
    have ho : IsOpen (f ⁻¹' Set.Ioi (1 / 2)) := isOpen_Ioi.preimage hc
    have he : f ⁻¹' Set.Ioi (1 / 2) = {0} := by
      ext x
      by_cases hx : x = 0
      · simp [f, hx] <;> norm_num
      · simp [f, hx] <;> norm_num
    rw [he] at ho
    exact not_isOpen_singleton (0 : ℝ) ho
