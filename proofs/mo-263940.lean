import OMAStatements.S_mo_263940

namespace OMA.P_mo_263940

open OMA.S_mo_263940

theorem solution : ∀ v : ℝ, Filter.Tendsto (GenContFract.of v).convs Filter.atTop (nhds v) :=
  fun v => GenContFract.of_convergence v

end OMA.P_mo_263940

theorem OMA.solution : type_of% @OMA.S_mo_263940.main := OMA.P_mo_263940.solution
