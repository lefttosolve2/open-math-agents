import OMAStatements.S_mo_361420

theorem OMA.solution : type_of% @OMA.S_mo_361420.main := fun n U _ V K hV ε hε p _ f g hf hg hf0 hg0 =>
  ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => U) (fun _ _ => hV) ⟨by linarith, hε⟩
    (fun t ht => (hf t ht).symm) (fun t ht => (hg t ht).symm) (hf0.trans hg0.symm)
