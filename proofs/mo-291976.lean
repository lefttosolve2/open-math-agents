import OMAStatements.S_mo_291976

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_291976.main := by
  intro f g s ε hf hg hs hsm hfg hε
  exact MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hf hg hs hsm hfg hε
