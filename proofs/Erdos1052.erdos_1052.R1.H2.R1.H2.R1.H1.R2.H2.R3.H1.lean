import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R3.H1
-- Credit: @brandgoett2001

theorem two_pow_mod_three (e : ℕ) : 2 ^ e % 3 = if Even e then 1 else 2 := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : Even n
    · have h' : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      simp [h, h']
    · have h' : Even (n + 1) := by rw [Nat.even_add_one]; exact h
      simp [h, h']

theorem three_dvd_of {p e : ℕ} (h2 : p % 3 = 2) (ho : Odd e) : 3 ∣ 1 + p ^ e := by
  have key : (1 + p ^ e) % 3 = (1 + (p % 3) ^ e % 3) % 3 := by
    rw [Nat.add_mod, Nat.pow_mod]
  rw [Nat.dvd_iff_mod_eq_zero, key, h2, two_pow_mod_three]
  simp [Nat.not_even_iff_odd.mpr ho]

theorem main_lemma : ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  rw [Nat.factorization_prod (fun p _ => by positivity), Finset.card_filter, Finsupp.finset_sum_apply]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) (three_dvd_of h.1 h.2)
  · exact Nat.zero_le _

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3.H1
  exact main_lemma
