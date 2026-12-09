import OMAStatements.S_mo_409077
import Mathlib

-- Problem: mo-409077
-- Upstream: https://mathoverflow.net/questions/409077
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_409077.main := by
  intro X hX ⟨del, copy, h1, h2⟩
  obtain ⟨x⟩ := hX
  have hdel : ∀ (p : X) (u : PUnit), ¬ del X p u := by
    intro p u hp
    have := congrFun (congrFun (h1 X PUnit (fun _ _ => False)) p) u
    rw [← this] at hp
    obtain ⟨b, hb, _⟩ := hp
    exact hb
  obtain ⟨p, _, hp, _⟩ := (h2 x x).2 rfl
  exact hdel _ _ hp
