import OMAStatements.S_mo_485300

open OMA.S_mo_485300

theorem OMA.solution : type_of% @OMA.S_mo_485300.main := by
  intro X Y Z _ _ _
  refine ⟨MeasureTheory.Measure.measurable_dirac, MeasureTheory.Measure.measurable_join,
    fun M s hs => MeasureTheory.Measure.join_apply hs,
    fun f hf => MeasureTheory.Measure.measurable_bind' hf,
    fun f hf x => MeasureTheory.Measure.dirac_bind hf x,
    fun μ => MeasureTheory.Measure.bind_dirac,
    fun μ f g hf hg => MeasureTheory.Measure.bind_bind hf.aemeasurable hg.aemeasurable⟩
