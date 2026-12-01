import OMAReductions.R_oeis_a216231_R1

-- Credit: @mariebks
open OMA.S_oeis_a216231

private lemma prefix_length (j : ℕ) : (seqList j).length = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [seqList, ih, Nat.add_assoc]

private lemma prefix_preserved (j i : ℕ) (hi : i < j + 2) :
    (seqList (j+1)).getD i 0 = (seqList j).getD i 0 :=
  List.getD_append _ _ _ _ (by rwa [prefix_length])

private lemma next_term (j : ℕ) : a (j+2) = step (seqList j) := by
  unfold a
  rw [prefix_preserved (j+1) (j+2) (by omega), seqList,
    List.getD_append_right _ _ _ _ (by rw [prefix_length])]
  simp [prefix_length]

private lemma dynamics (j : ℕ) :
    a (j+1) ≤ a (j+2) ∧ (¬ (a (j+2)).Prime → a (j+2) = a j + a (j+1)) := by
  have hlast : (seqList j).getD (j+1) 0 = a (j+1) :=
    (prefix_preserved j (j+1) (by omega)).symm
  rw [next_term, step]
  simp only [prefix_length, Nat.add_sub_cancel, show j+2-1 = j+1 by omega, hlast]
  split
  next k hk =>
    have hmem := List.mem_filter.mp (List.mem_of_getLast? hk)
    have htest : 0 < k ∧ (a (j+1) + (seqList j).getD k 0).Prime :=
      of_decide_eq_true hmem.2
    exact ⟨Nat.le_add_right _ _, fun hn => (hn htest.2).elim⟩
  next =>
    exact ⟨Nat.le_add_right _ _, fun _ => Nat.add_comm _ _⟩

theorem OMA.solution : OMA.R_oeis_a216231_R1.H2 := by
  constructor
  · apply monotone_nat_of_le_succ
    intro j
    cases j with
    | zero => decide
    | succ j => exact (dynamics j).1
  · exact fun j => (dynamics j).2
