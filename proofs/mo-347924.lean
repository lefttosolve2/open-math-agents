import OMAStatements.S_mo_347924
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_347924.main := by
  intro V G
  refine ⟨ULift Bool, V, ⊥, G, ⟨⟨ULift.up true, ULift.up false, by simp⟩⟩, ⟨?_⟩⟩
  let c : V → ((⊥ : SimpleGraph (ULift Bool)) →g G) := fun x =>
    { toFun := fun _ => x
      map_rel' := fun h => absurd h (by simp) }
  refine ⟨⟨c, ?_⟩, ?_⟩
  · intro x y h
    have := congrArg (fun f : ((⊥ : SimpleGraph (ULift Bool)) →g G) => f (ULift.up true)) h
    exact this
  · intro x y
    constructor
    · intro h
      exact h.2 (ULift.up true)
    · intro h
      refine ⟨?_, fun _ => h⟩
      intro e
      have h2 := congrArg (fun f : ((⊥ : SimpleGraph (ULift Bool)) →g G) => f (ULift.up true)) e
      have h3 : x = y := h2
      exact G.ne_of_adj h h3
