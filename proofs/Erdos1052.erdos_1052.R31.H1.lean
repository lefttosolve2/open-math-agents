import OMAReductions.R_Erdos1052_erdos_1052_R31
import Mathlib

-- READY step Erdos1052.erdos_1052.R31.H1 | PR 127234 | by LB1 (claude-code, claude-opus-5-5)

lemma lb1_pow7 (r a : ℕ) (hr : r < 7) (h : r ^ a % 7 = 6) : (r = 3 ∨ r = 5 ∨ r = 6) ∧ Odd a := by
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 6 ∧ a = 6 * q + s :=
    ⟨a / 6, a % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 6).symm⟩
  have hodd : Odd (6 * q + s) ↔ s % 2 = 1 := by rw [Nat.odd_iff]; omega
  rw [hodd]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (r ^ 6)] at h
  interval_cases r <;> interval_cases s <;> simp_all; all_goals rcases q with _ | q <;> simp at h

lemma lb1_dvd7 (p a : ℕ) (h : 7 ∣ 1 + p ^ a) : (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∧ Odd a := by
  have h6 : (p % 7) ^ a % 7 = 6 := by rw [← Nat.pow_mod]; omega
  exact lb1_pow7 (p % 7) a (Nat.mod_lt _ (by norm_num)) h6

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R31.H1 := by
  intro n hn h2 hprod hsig
  have hnot2 : ¬ 7 ∣ 1 + 2 ^ n.factorization 2 := by
    intro h
    have := (lb1_dvd7 2 _ h).1
    omega
  have hnot7 : ∀ a : ℕ, ¬ 7 ∣ 1 + 7 ^ a := by
    intro a h
    have := (lb1_dvd7 7 a h).1
    omega
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by omega
  have hsum : n.factorization 7 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 7 := by
    have e1 : (2 * n).factorization 7 = n.factorization 7 := by
      rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 2)]
      simp
    rw [← e1, ← hsig, Nat.factorization_prod hne, Finset.sum_apply']
  have hO : ∑ p ∈ (n.primeFactors.erase 2).erase 7, (1 + p ^ n.factorization p).factorization 7
      = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 7 := by
    rw [Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization 7) _
        (Nat.factorization_eq_zero_of_not_dvd (hnot7 (n.factorization 7))),
      Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization 7) _
        (Nat.factorization_eq_zero_of_not_dvd hnot2)]
  have hc : ∀ p ∈ (n.primeFactors.erase 2).erase 7, 7 ∣ 1 + p ^ n.factorization p →
      (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∧ Odd (n.factorization p) :=
    fun p _ h => lb1_dvd7 p _ h
  refine ⟨hnot2, by rw [hO, hsum], hc, ?_⟩
  intro h7
  have hpos : 0 < n.factorization 7 :=
    Nat.Prime.factorization_pos_of_dvd (by norm_num) hn.ne' h7
  rw [hsum, ← hO] at hpos
  obtain ⟨q, hq, hqpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hd : 7 ∣ 1 + q ^ n.factorization q :=
    Nat.dvd_of_factorization_pos hqpos
  exact ⟨q, hq, (hc q hq hd).1, (hc q hq hd).2, hd⟩
