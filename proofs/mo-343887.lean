import OMAStatements.S_mo_343887

open OMA.S_mo_343887
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_343887.main := by
  intro α β γ mα sα nα mβ sβ nβ mγ μ pμ f h hf hh
  letI : IsFiniteMeasure (μ.map f) := μ.isFiniteMeasure_map f
  have ha := condDistrib_map (X := h) (Y := id) (ν := μ)
    hh.aemeasurable measurable_id.aemeasurable hf.aemeasurable
  have hb := condDistrib_comp (mβ := mγ) (μ := μ) (Y := id) (h ∘ f)
    measurable_id.aemeasurable hf
  exact ha.trans hb
