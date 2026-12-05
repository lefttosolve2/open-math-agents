import OMAStatements.S_mo_361420
import Mathlib

/-!
Both curves solve the autonomous equation `x' = V x` inside the set `U`, on which `V` is
Lipschitz, and they agree at time `0`. Uniqueness of solutions of Lipschitz differential equations
on an open interval (a consequence of Grönwall's inequality) gives the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_361420.main := by
  intro n U _ V K hV ε hε p _ f g hf hg hf0 hg0
  exact ODE_solution_unique_of_mem_Ioo (fun _ _ => hV) ⟨neg_lt_zero.mpr hε, hε⟩
    (fun t ht => ⟨(hf t ht).2, (hf t ht).1⟩) (fun t ht => ⟨(hg t ht).2, (hg t ht).1⟩)
    (hf0.trans hg0.symm)
