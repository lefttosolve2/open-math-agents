import OMAStatements.S_oeis_a340739

open OMA.S_oeis_a340739 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340739.main) := fun h => h 1 le_rfl <| by
  convert Set.finite_empty
  refine Set.eq_empty_of_forall_notMem fun n ⟨_, ha⟩ => ?_
  have hm : a n ∈ {e : ℕ | 1 ≤ e ∧ f^[e] (x n) < x n} :=
    Nat.sInf_mem (Nat.nonempty_of_pos_sInf (ha ▸ one_pos : 0 < a n))
  have ht : x n = 4 * (x n / 4) + 3 := by unfold x; split_ifs <;> omega
  rw [ha, Set.mem_setOf, Function.iterate_one, ht, f, show 3 * (4 * (x n / 4) + 3) + 1 = 2 * (6 * (x n / 4) + 5) by ring,
    padicValNat.mul two_ne_zero (by omega), padicValNat.self one_lt_two,
    padicValNat.eq_zero_of_not_dvd (by omega)] at hm
  omega
