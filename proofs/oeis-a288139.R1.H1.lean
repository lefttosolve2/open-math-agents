import OMAReductions.R_oeis_a288139_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

namespace OMA.A288139

open OMA.S_oeis_a288139 OMA.R_oeis_a288139_R1

private theorem next_fresh (l : List ℕ) : next l ∉ l := by
  let S := {m : ℕ | 0 < m ∧ m ∉ l ∧ wt (l.headD 0 + m) ≤ 4}
  have pos : 1 ≤ sInf S := next_pos l
  have inhabited : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at pos
    omega
  exact (Nat.sInf_mem inhabited).2.1

/-- Reversing the construction list puts its newest term at index j. -/
private theorem newest (j : ℕ) : a (j+1) = (terms j).getD 0 0 := by
  simp only [a, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  rw [List.getD_reverse j (by rw [terms_length]; omega), terms_length]
  simp

private theorem seen {i j : ℕ} (h : i ≤ j) : a (i+1) ∈ terms j := by
  induction h with
  | refl =>
    rw [newest, List.getD_eq_getElem _ _ (by rw [terms_length]; omega)]
    exact List.getElem_mem _
  | step _ ih => exact List.mem_cons_of_mem _ ih

private theorem different {i j : ℕ} (h : i < j) : a (i+1) ≠ a (j+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  intro eq
  have old := seen (i := i) (j := k) (by omega)
  rw [eq, newest] at old
  exact next_fresh (terms k) old

end OMA.A288139

theorem OMA.solution : OMA.R_oeis_a288139_R1.H1 := by
  intro m hm n hn eq
  change 1 ≤ m at hm
  change 1 ≤ n at hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rcases lt_trichotomy i j with h | rfl | h
  · exact (OMA.A288139.different h eq).elim
  · rfl
  · exact (OMA.A288139.different h eq.symm).elim
