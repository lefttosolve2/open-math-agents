import OMAReductions.R_oeis_a131616_R1_H2_R1

-- Step oeis-a131616.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a131616.R1.H2.R1
-- Credit: @josusanmartin
-- Since 3 to the 500 is 1 mod 10000, k mod 500 fixes the last four digits of 3 to the k, and for each listed residue the thousands digit is 6.

lemma oma_dig : ∀ d n : ℕ, n / 10 ^ d % 10 = 6 → 6 ∈ Nat.digits 10 n := by
  intro d
  induction d with
  | zero =>
    intro n h
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hn]
    simp at h
    simp [h]
  | succ d ih =>
    intro n h
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hn]
    apply List.mem_cons_of_mem
    apply ih
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

theorem OMA.solution : OMA.R_oeis_a131616_R1_H2_R1.H2 := by
  intro k _ hr
  have h1 : (3 ^ 500) ^ (k / 500) % 10000 = 1 := by
    have h0 : 3 ^ 500 % 10000 = 1 := by
      rw [show (500 : ℕ) = 100 * 5 from rfl, pow_mul, Nat.pow_mod]
      decide
    rw [Nat.pow_mod, h0, one_pow]
    all_goals norm_num
  have hmod : 3 ^ k % 10000 = 3 ^ (k % 500) % 10000 := by
    conv_lhs => rw [← Nat.div_add_mod k 500, pow_add, pow_mul]
    rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod]
  have hd3 : ∀ c : ℕ, c % 10000 / 1000 % 10 = c / 1000 % 10 := by
    intro c
    omega
  have hd : 3 ^ k / 10 ^ 3 % 10 = 6 := by
    show 3 ^ k / 1000 % 10 = 6
    rw [← hd3, hmod]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  exact oma_dig 3 _ hd
