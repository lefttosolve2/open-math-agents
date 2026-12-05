import OMAStatements.S_mo_490942

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_490942.main := by
  intro f hf
  exact lintegral_lintegral_swap hf
