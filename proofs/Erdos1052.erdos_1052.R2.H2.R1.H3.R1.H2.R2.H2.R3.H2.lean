import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R3

theorem L1 : ∀ (p k : ℕ), p % 3 = 2 → Odd k → 3 ∣ 1 + p ^ k := by
  intro p k hp hk
  have hd : 3 ∣ p + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨j, hj⟩ := hk
  rw [hj, Nat.add_comm 1]
  apply dvd_trans hd
  simpa only [Nat.mul_comm j 2, two_mul] using
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2.add_one_dvd_pow_odd_add_one p j)

theorem L2 : ∀ (p k : ℕ), p % 3 = 2 → Odd k → 1 ≤ (1 + p ^ k).factorization 3 := by
  intro p k hmod hk
  have hp : Nat.Prime 3 := by decide
  have hn : 1 + p ^ k ≠ 0 := by omega
  have hd : 3 ^ 1 ∣ 1 + p ^ k := by
    simpa only [pow_one] using L1 p k hmod hk
  have hiff : 3 ^ 1 ∣ 1 + p ^ k ↔ 1 ≤ (1 + p ^ k).factorization 3 := by
    apply Nat.Prime.pow_dvd_iff_le_factorization <;> assumption
  exact hiff.mp hd

theorem L3 : ∀ (P : Finset ℕ) (e : ℕ → ℕ), 0 < Finset.prod P (fun p => 1 + p ^ e p) := by
  intro P e
  apply Finset.prod_pos
  intro p hp
  omega

theorem L4 : ∀ (P : Finset ℕ) (e : ℕ → ℕ), (Finset.prod P (fun p => 1 + p ^ e p)).factorization 3 = Finset.sum P (fun p => (1 + p ^ e p).factorization 3) := by
  classical
  intro P e
  induction P using Finset.induction_on with
  | empty =>
    simp [Nat.factorization_one]
  | @insert p P hp ih =>
    have h : 1 + p ^ e p ≠ 0 := by omega
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul h (L3 P e).ne', Finsupp.add_apply, ih]

theorem L5 : ∀ (P : Finset ℕ) (s : ℕ → Prop) [DecidablePred s] (f : ℕ → ℕ), (∀ (p : ℕ), p ∈ P → s p → 1 ≤ f p) → (P.filter s).card ≤ Finset.sum P f := by
  intro P s hs f hf
  calc
    (P.filter s).card = Finset.sum (P.filter s) (fun _ => (1 : ℕ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Finset.sum (P.filter s) f := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hp
      exact hf p hpP hps
    _ ≤ Finset.sum P f := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p _ _
      exact Nat.zero_le (f p)

theorem L6 : ∀ (P : Finset ℕ) (e : ℕ → ℕ) [DecidablePred (fun p : ℕ => p % 3 = 2 ∧ Odd (e p))], (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (Finset.prod P (fun p => 1 + p ^ e p)).factorization 3 := by
  intro P e inst
  rw [L4 P e]
  exact @L5 P (fun p => p % 3 = 2 ∧ Odd (e p)) inst
    (fun p => (1 + p ^ e p).factorization 3)
    (fun p _ hp => L2 p (e p) hp.1 hp.2)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R3.H2
  intro P e
  exact @L6 P e _
