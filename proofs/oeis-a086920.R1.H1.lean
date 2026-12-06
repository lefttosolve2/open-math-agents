import OMAReductions.R_oeis_a086920_R1

open OMA.S_oeis_a086920

private lemma pos_a_of_witness {n k : ℕ} (hk : 0 < k) (hp : (followedByOne k n).Prime) :
    0 < a n := by
  have hne : {j : ℕ | 0 < j ∧ (followedByOne j n).Prime}.Nonempty := ⟨k, hk, hp⟩
  exact (Nat.sInf_mem hne).1

theorem OMA.solution : OMA.R_oeis_a086920_R1.H1 := by
  intro n h1 h7
  interval_cases n
  · exact pos_a_of_witness (k := 1) (by decide) (by
      have h : followedByOne 1 1 = 11 := by decide
      rw [h]; norm_num)
  · exact pos_a_of_witness (k := 3) (by decide) (by
      have h : followedByOne 3 2 = 331 := by decide
      rw [h]; norm_num)
  · exact pos_a_of_witness (k := 2) (by decide) (by
      have h : followedByOne 2 3 = 2221 := by decide
      rw [h]; norm_num)
  · exact pos_a_of_witness (k := 3) (by decide) (by
      have h : followedByOne 3 4 = 33331 := by decide
      rw [h]; norm_num)
  · exact pos_a_of_witness (k := 3) (by decide) (by
      have h : followedByOne 3 5 = 333331 := by decide
      rw [h]; norm_num)
  · exact pos_a_of_witness (k := 3) (by decide) (by
      have h : followedByOne 3 6 = 3333331 := by decide
      rw [h]; norm_num)
  · exact pos_a_of_witness (k := 3) (by decide) (by
      have h : followedByOne 3 7 = 33333331 := by decide
      rw [h]; norm_num)
