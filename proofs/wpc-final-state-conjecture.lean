import OMAStatements.S_wpc_final_state_conjecture

/-!
# Disproof of the formalized Final State Conjecture

Since `PhysicalModel` places no constraints on `evolvesTo`, instantiating it with
`Data := Unit`, all predicates `True`, and `evolvesTo := fun _ _ => False` yields an
immediate counterexample.
-/

open OMA.S_wpc_final_state_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_final_state_conjecture.main) := by
  intro h
  let model : PhysicalModel := {
    Data := Unit
    isGeneric := fun _ => True
    isAsymptoticallyFlat := fun _ => True
    isVacuum := fun _ => True
    evolvesTo := fun _ _ => False
  }
  obtain ⟨_, hEv, _⟩ := h model () ⟨trivial, trivial, trivial⟩
  exact hEv
