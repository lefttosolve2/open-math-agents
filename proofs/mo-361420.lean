import OMAStatements.S_mo_361420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361420.main := by
  intro n U _ V K hK ε hε p _ f g hf hg hf0 hg0
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => U) (K := K)
    (fun _ _ => hK) (Set.mem_Ioo.2 ⟨by linarith, hε⟩)
    (fun t ht => ⟨(hf t ht).2, (hf t ht).1⟩) (fun t ht => ⟨(hg t ht).2, (hg t ht).1⟩)
    (by rw [hf0, hg0])
