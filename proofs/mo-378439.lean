import OMAStatements.S_mo_378439

namespace OMA.P_mo_378439

open OMA.S_mo_378439

theorem solution : type_of% @OMA.S_mo_378439.main := by
  intro x y
  refine ⟨?_, rfl, rfl⟩
  have h1 : (fun s : ℝ => deriv (fun t : ℝ => u t y) s) = fun _ => 0 :=
    funext fun s => deriv_const s y
  have h2 : (fun s : ℝ => deriv (fun t : ℝ => u x t) s) = fun _ => 1 :=
    funext fun s => (hasDerivAt_id s).deriv
  rw [h1, h2, deriv_const, deriv_const, add_zero]

end OMA.P_mo_378439

theorem OMA.solution : type_of% @OMA.S_mo_378439.main :=
  OMA.P_mo_378439.solution
