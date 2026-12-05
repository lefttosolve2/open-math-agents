import OMAStatements.S_oeis_a340739

namespace OMA.S_oeis_a340739

lemma x_mod4 (n : ℕ) (hn : 1 ≤ n) : ∃ t, x n = 4 * t + 3 := by
  exact ⟨x n / 4, by unfold x; split_ifs <;> omega⟩

lemma f_val (t : ℕ) : f (4 * t + 3) = 6 * t + 5 := by
  unfold f
  have h : 3 * (4 * t + 3) + 1 = 2 * (6 * t + 5) := by ring
  rw [h]
  have hv : padicValNat 2 (2 * (6 * t + 5)) = 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
      padicValNat.eq_zero_of_not_dvd (by omega)]
  rw [hv, pow_one, Nat.mul_div_cancel_left _ (by norm_num)]

lemma a_ne_one (n : ℕ) (hn : 1 ≤ n) : a n ≠ 1 := by
  intro ha
  obtain ⟨t, ht⟩ := x_mod4 n hn
  unfold a at ha
  have hne : {e : ℕ | 1 ≤ e ∧ f^[e] (x n) < x n}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    simp [hc, Nat.sInf_empty] at ha
  have hm := (Nat.sInf_mem hne).2
  rw [ha, Function.iterate_one, ht, f_val] at hm
  omega

end OMA.S_oeis_a340739

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340739.main) := by
  intro h
  apply h 1 le_rfl
  exact Set.finite_empty.subset fun n hn => (OMA.S_oeis_a340739.a_ne_one n hn.1 hn.2).elim
