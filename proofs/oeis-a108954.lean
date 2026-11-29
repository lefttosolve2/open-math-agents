import OMAStatements.S_oeis_a108954

theorem OMA.solution : type_of% @OMA.S_oeis_a108954.main := by
  ext (_ | n)
  · simp
  simp only [PowerSeries.coeff_mk, OMA.S_oeis_a108954.a, Nat.primeCounting, Nat.primeCounting', if_neg n.succ_ne_zero]
  rw [show 2 * (n + 1) + 1 = n + 1 + 1 + (n + 1) by ring, Nat.count_add, Nat.add_sub_cancel_left,
    Nat.count_eq_card_filter_range]
  refine Finset.card_nbij' (· + 1) (· - 1) (fun k hk => ?_) (fun k hk => ?_) (fun k _ => rfl) fun k hk => ?_ <;>
    simp at hk ⊢
  · exact ⟨hk.1, by rw [show k + 1 + (n + 1) = n + 1 + 1 + k by ring]; exact hk.2⟩
  · exact ⟨hk.1.2, by rw [show n + 1 + 1 + (k - 1) = k + (n + 1) by omega]; exact hk.2⟩
  · omega
