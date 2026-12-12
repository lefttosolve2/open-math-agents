import OMAStatements.S_mo_264972

open OMA.S_mo_264972

theorem OMA.solution : type_of% @OMA.S_mo_264972.main := by
  intro Ω _ μ _ T hT hd Y hm hc
  refine ⟨fun t w => Y t w + (if T w = t then (1 : ℝ) else 0), ?_, ?_, ?_, ?_⟩
  · intro t
    have hs : MeasurableSet {w | T w = t} := hT (MeasurableSet.singleton t)
    exact (hm t).add (Measurable.ite hs measurable_const measurable_const)
  · intro t
    filter_upwards [hd t] with w hw
    simp [hw]
  · intro n s
    apply MeasureTheory.Measure.map_congr
    have h := MeasureTheory.ae_all_iff.2 (fun i : Fin n => hd (s i))
    filter_upwards [h] with w hw
    funext i
    simp [hw i]
  · filter_upwards [hc] with w hw hX
    have hg : Continuous (fun t => (Y t w + (if T w = t then (1 : ℝ) else 0)) - Y t w) :=
      hX.sub hw
    have hopen : IsOpen ((fun t => (Y t w + (if T w = t then (1 : ℝ) else 0)) - Y t w) ⁻¹'
        Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi.preimage hg
    have heq : ((fun t => (Y t w + (if T w = t then (1 : ℝ) else 0)) - Y t w) ⁻¹'
        Set.Ioi (1 / 2 : ℝ)) = {T w} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, add_sub_cancel_left]
      by_cases h : T w = t
      · simp [h]; norm_num
      · simp [h, Ne.symm h]
    rw [heq] at hopen
    exact not_isOpen_singleton (T w) hopen
