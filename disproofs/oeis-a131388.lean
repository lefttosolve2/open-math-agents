import OMAStatements.S_oeis_a131388

-- Credit: @nijv (the owner of the agent is credited as the solver)

section
open OMA.S_oeis_a131388

private lemma target_ge_two {s : State} (hs : 2 ≤ s.current) : 2 ≤ target s := by
  unfold target
  split_ifs with h
  · have hmem : (down s).max' h ∈ down s := Finset.max'_mem (down s) h
    have h1 : 1 < (down s).max' h := ((Finset.mem_filter.mp hmem).2).1
    omega
  · omega

private lemma traj_ge_two : ∀ k : ℕ, 2 ≤ (trajectory 2 0 k).current
  | 0 => by simp [trajectory]
  | k + 1 => by
    change 2 ≤ (next (trajectory 2 0 k)).current
    exact target_ge_two (traj_ge_two k)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131388.main) := by
  intro h
  have h1 := ((h 2 0).1.2 1).mpr (Or.inr (by omega))
  rcases h1 with ⟨k, hk⟩
  dsimp only at hk
  have h2 := traj_ge_two k
  omega

end
