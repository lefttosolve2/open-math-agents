import OMAStatements.S_oeis_a072834

open OMA.S_oeis_a072834 Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a072834.main := by
  have c : ∀ n, a n = 4 * n + pa (n % 4) := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih => match n, ih with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | m + 4, ih => rw [show a (m + 4) = a m + 16 from rfl, ih m (by omega), Nat.add_mod_right]; ring
  have b (n : ℕ) (hn : 0 < n) : 4 ≤ (a n : ℝ) / n ∧ (a n : ℝ) / n ≤ 4 + 4 / n := by
    have : 4 * n ≤ a n ∧ a n ≤ 4 * n + 4 := by rw [c]; unfold pa; split_ifs <;> omega
    rw [le_div_iff₀ (by exact_mod_cast hn), div_le_iff₀ (by exact_mod_cast hn), add_mul,
      div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
    exact_mod_cast this
  refine ⟨c, tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun n : ℕ => 4 + 4 / (n : ℝ)) tendsto_const_nhds
    (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).const_add 4) ?_ ?_,
    fun n hn => (b n hn).1, fun n => rfl⟩ <;> filter_upwards [eventually_gt_atTop 0] with n hn
  exacts [(b n hn).1, (b n hn).2]
