import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R2
-- Credit: @gitcommit90
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ),     (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤       (∏ p ∈ P, (1 + p ^ e p)).factorization 3

-- Helper lemmas.
namespace StepLemmas

lemma three_dvd {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h2 : p ^ 2 % 3 = 1 := by simp [Nat.pow_mod, hp]
  have h3 : p ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, hp]
    simp
  omega

lemma v2_one {x : ℕ} (h4 : x % 4 = 1) : (1 + x).factorization 2 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 1 + x = 2 * m := ⟨(1 + x) / 2, by omega⟩
  have hmodd : ¬ 2 ∣ m := by omega
  have hm0 : m ≠ 0 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hmodd]

lemma odd_sq_factor {n : ℕ} (hn : 0 < n) (h : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push_neg at h
  obtain ⟨r, hr, hrr⟩ := h
  have hmn : n / 2 ^ padicValNat 2 n ∣ n := Nat.div_dvd_of_dvd pow_padicValNat_dvd
  have hr2 : r ^ 2 ∣ n := by rw [pow_two]; exact hrr.trans hmn
  have hne : r ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ n / 2 ^ padicValNat 2 n := (dvd_mul_right 2 2).trans hrr
    have h3 := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    rw [Nat.factorization_def n Nat.prime_two] at h3
    exact h3 h2
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, (dvd_pow_self r (by norm_num)).trans hr2, hn.ne'⟩, hne,
    (hr.pow_dvd_iff_le_factorization hn.ne').mp hr2⟩

end StepLemmas

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2.H2 := by
  intro P e
  rw [Nat.factorization_prod_apply (fun p _ => by positivity), Finset.card_filter]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity)
      (StepLemmas.three_dvd h.1 h.2)
  · exact Nat.zero_le _
