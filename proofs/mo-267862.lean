import OMAStatements.S_mo_267862

open OMA.S_mo_267862

theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  let w := Equiv.swap (0:Fin 3) 1 * Equiv.swap (1:Fin 3) 2
  let X : M := !![1,0,0;0,1,1;0,0,1]
  let Y : M := !![1,1,0;0,1,0;0,0,1]
  refine ⟨w,X,Y,Y,?_⟩
  dsimp [w,X,Y,Upper,InBoth]
  decide +kernel
