import OMAStatements.S_mo_343476

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_343476.main := by
  intro F f g hF hg hbound hlim
  exact tendsto_integral_of_dominated_convergence g hF hg hbound hlim
