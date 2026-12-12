import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a339624.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a339624.R1.H2.R1.H1.R1.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a339624


theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n k hn hn' hk hk'
  have check : ∀ i : Fin 40, ∀ j : Fin 16,
      ¬ OMA.S_oeis_a339624.Pal ((i.val + 61) ^ (j.val + 5)) := by
    unfold OMA.S_oeis_a339624.Pal
    decide +kernel
  have h := check ⟨n - 61, by omega⟩ ⟨k - 5, by omega⟩
  simpa only [Nat.sub_add_cancel (show 61 ≤ n by omega), Nat.sub_add_cancel hk] using h
