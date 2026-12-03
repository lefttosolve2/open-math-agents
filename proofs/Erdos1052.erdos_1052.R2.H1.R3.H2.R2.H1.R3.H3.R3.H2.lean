import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3

theorem L1 : ∀ (p : ℕ), p % 3 = 2 → ∀ (k : ℕ), ((p ^ 2) ^ k) % 3 = 1 := by
  intro p hp k
  have hsq : (p ^ 2) % 3 = 1 := by
    rw [pow_two, Nat.mul_mod p p 3, hp] <;> decide
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod ((p ^ 2) ^ k) (p ^ 2) 3, ih, hsq] <;> decide

theorem L2 : ∀ (p a : ℕ), p % 3 = 2 → Odd a → 3 ∣ 1 + p ^ a := by
  intro p a hp ha
  obtain ⟨k, hk⟩ := ha
  have ha' : a = 2 * k + 1 := by omega
  have hpow : p ^ a % 3 = 2 := by
    rw [ha', pow_succ, pow_mul, Nat.mul_mod ((p ^ 2) ^ k) p 3, L1 p hp k, hp] <;>
      decide
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod 1 (p ^ a) 3, hpow] <;> decide

theorem L3 : ∀ (p a : ℕ), p % 3 = 2 → Odd a → 1 ≤ (1 + p ^ a).factorization 3 := by
  intro p a hp ha
  have hn : 1 + p ^ a ≠ 0 := by positivity
  have hd : 3 ∣ 1 + p ^ a := L2 p a hp ha
  change 0 < (1 + p ^ a).factorization 3
  apply (by decide : Nat.Prime 3).factorization_pos_of_dvd <;> assumption

theorem L4 : ∀ (P : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] (f : ℕ → ℕ), (∀ p ∈ P, Q p → 1 ≤ f p) → (P.filter Q).card ≤ ∑ p ∈ P, f p := by
  intro P Q inst f hf
  calc
    (P.filter Q).card = ∑ _p ∈ P.filter Q, (1 : ℕ) := by simp
    _ = ∑ p ∈ P, (if Q p then (1 : ℕ) else 0) := by rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ P, f p := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases h : Q p
      · rw [if_pos h]
        exact hf p hp h
      · rw [if_neg h]
        exact Nat.zero_le (f p)

theorem L5 : ∀ (P : Finset ℕ) (f : ℕ → ℕ) (q : ℕ), (∀ p : ℕ, f p ≠ 0) → (∏ p ∈ P, f p).factorization q = ∑ p ∈ P, (f p).factorization q := by
  intro P f q hf
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : (∏ p ∈ s, f p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p _ => hf p)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Nat.factorization_mul (hf a) hs, Finsupp.add_apply, ih]

theorem L6 : ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  have hnz : ∀ p : ℕ, 1 + p ^ e p ≠ 0 := by
    intro p
    exact ne_of_gt (by positivity)
  rw [L5 P (fun p => 1 + p ^ e p) 3 hnz]
  exact L4 P (fun p => p % 3 = 2 ∧ Odd (e p))
    (fun p => (1 + p ^ e p).factorization 3)
    (fun p _ hp => L3 p (e p) hp.1 hp.2)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3.H2
  exact L6
