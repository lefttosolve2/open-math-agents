import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1

-- Step opg-directed-cycle-of-length-twice-the-minimum-outdegree.R1.H2.R1.H1: hypothesis H1 of reduction opg-directed-cycle-of-length-twice-the-minimum-outdegree.R1.H2.R1
-- Credit: @benfavre

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree in
theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1.H1 := by
  intro V _ _ G _ k hO _ hk hk1
  have nbr : 1 ≤ k → ∀ v, ∃ w, G.Adj v w := by
    intro h1 v
    have := hk v
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := by
      unfold outdegree at this; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  interval_cases k
  · obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨fun _ => v, ?_, ?_⟩
    · intro a b _; exact Fin.ext (by omega)
    · intro i; exact i.elim0
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨w, hvw⟩ := nbr le_rfl v
    obtain ⟨x, hwx⟩ := nbr le_rfl w
    have loop : ∀ a, ¬ G.Adj a a := fun a h => hO a a h h
    have hvw' : v ≠ w := fun h => loop v (h ▸ hvw)
    have hwx' : w ≠ x := fun h => loop w (h ▸ hwx)
    have hvx : v ≠ x := fun h => hO w x hwx (h ▸ hvw)
    refine ⟨![v, w, x], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
    · intro i
      fin_cases i <;> simpa
