import OMAStatements.S_oeis_a273400

open OMA.S_oeis_a273400

private lemma growth (n : ℕ) : 2 ^ n ≤ catalan (n + 1) := by
  induction n with
  | zero => simp [catalan_one]
  | succ n ih =>
    rw [catalan_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc, pow_succ]
    simp [catalan_zero]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a273400.main := by
  refine (Set.finite_lt_nat 4).subset fun n hn => ?_
  by_contra h
  simp only [Set.mem_ofPred_eq, not_lt] at h hn
  have lower (j : ℕ) (hj : 0 < j) : 2 ^ (j - 1) ≤ catalan j := by
    simpa [Nat.sub_add_cancel hj] using growth (j - 1)
  let m := catalan n
  have hm : 8 ≤ m := (Nat.pow_le_pow_right two_pos (by omega : 3 ≤ n - 1)).trans (lower n (by omega))
  have hs : 4 * m < catalan m := by
    have he := lower m (by omega)
    rw [show m - 1 = (m - 4) + 3 by omega, pow_add] at he
    have := (m - 4).lt_two_pow_self
    norm_num at he
    omega
  have hb : 10 ^ m ≤ a n := by
    apply (Nat.pow_le_pow_left (show 10 ≤ 2 ^ 4 by decide) m).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right two_pos (by omega : 4 * m ≤ catalan m - 1)).trans
      (lower (catalan m) (by omega))
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide) hn.le).trans hb))
    (Nat.lt_base_pow_length_digits (by decide))
