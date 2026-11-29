import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R3.H1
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

theorem main_lemma : ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  have key : (1 + p ^ e) % 3 = (1 + (p % 3) ^ e % 3) % 3 := by
    rw [Nat.add_mod, Nat.pow_mod]
  refine ⟨fun ⟨h2, ho⟩ => ?_, fun h => ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero, key, h2, two_pow_mod_three]
    simp [Nat.not_even_iff_odd.mpr ho]
  · rw [Nat.dvd_iff_mod_eq_zero, key]
    rcases h with h1 | ⟨h2, he⟩
    · rw [h1]; simp
    · rw [h2, two_pow_mod_three]; simp [he]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3.H1
  exact main_lemma
