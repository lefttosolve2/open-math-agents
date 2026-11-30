import OMAReductions.R_Erdos396_erdos_396_R32
import Mathlib

-- READY step Erdos396.erdos_396.R32.H1 | PR 126520 | by LB1 (claude-code, claude-opus-5-5)

lemma lb1h_cb (n p : ℕ) (hp6 : 6 < p) (hp : p.Prime) (h1 : 2 * p ≤ n) (h2 : n < 3 * p) :
    (n.centralBinom).factorization p = (if 5 * p ≤ 2 * n then 1 else 0) := by
  have hlog : Nat.log p (2 * n) < 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_two]
    have h7 : 7 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    linarith
  have hd : n / p = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hdm := Nat.div_add_mod n p
  rw [hd] at hdm
  have hmod : n % p = n - 2 * p := by omega
  have hn1 : 2 * n - n = n := by omega
  have h22 : Finset.Ico 1 2 = {1} := by decide
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega) hlog, h22, Finset.filter_singleton, hn1]
  simp only [pow_one]
  split_ifs with h6 h5 <;> first | omega | simp

lemma lb1_cbA (n p : ℕ) (hp4 : 4 < p) (hp : p.Prime) (h1 : p ≤ n) (h2 : n < 2 * p) :
    (n.centralBinom).factorization p = (if 3 * p ≤ 2 * n then 1 else 0) := by
  have hlog : Nat.log p (2 * n) < 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_two]
    have h5 : 5 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    linarith
  have hd : n / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hdm := Nat.div_add_mod n p
  rw [hd] at hdm
  have hmod : n % p = n - p := by omega
  have hn1 : 2 * n - n = n := by omega
  have h22 : Finset.Ico 1 2 = {1} := by decide
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega) hlog, h22, Finset.filter_singleton, hn1]
  simp only [pow_one]
  split_ifs with h6 h5 <;> first | omega | simp

lemma lb1h_notdvd (n p : ℕ) (hp : p.Prime) (h1 : p ≤ n) (h2 : n < p ^ 2) :
    ¬ p ∣ n.choose p := by
  have := Fact.mk hp
  intro hd
  have hm : n.choose p ≡ (n % p).choose (p % p) * (n / p).choose (p / p) [MOD p] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  have h0 : n.choose p ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 hd
  rw [Nat.mod_self, Nat.div_self hp.pos, Nat.choose_zero_right, one_mul,
    Nat.choose_one_right] at hm
  have h3 : n / p ≡ 0 [MOD p] := hm.symm.trans h0
  have h4 : p ∣ n / p := (Nat.modEq_zero_iff_dvd).1 h3
  have h5 : 0 < n / p := Nat.div_pos h1 hp.pos
  have h6 : n < p * p := by simpa [sq] using h2
  have h7 : n / p < p := Nat.div_lt_of_lt_mul h6
  have h8 : p ≤ n / p := Nat.le_of_dvd h5 h4
  omega

lemma lb1h_df (n k p : ℕ) (hp : p.Prime) (hk : k < p) (hn : n < p ^ 2) :
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  rcases lt_or_ge n (k + 1) with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    simp
  · rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos h).ne', Finsupp.add_apply]
    rcases Nat.lt_or_ge (k + 1) p with h2 | h2
    · rw [Nat.factorization_factorial_eq_zero_of_lt h2, zero_add]
      exact Nat.factorization_choose_le_one hn
    · have hpk : k + 1 = p := by omega
      have hpn : p ≤ n := by omega
      have hnd : ¬ p ∣ n.choose (k + 1) := by
        rw [hpk]
        exact lb1h_notdvd n p hp hpn hn
      have hz : (n.choose (k + 1)).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hnd
      have hf0 : (p - 1).factorial.factorization p = 0 :=
        Nat.factorization_factorial_eq_zero_of_lt (by omega)
      have hf1 : p.factorization p = 1 := Nat.Prime.factorization_self hp
      rw [hz, hpk, ← Nat.mul_factorial_pred hp.ne_zero,
        Nat.factorization_mul hp.ne_zero (Nat.factorial_ne_zero _), Finsupp.add_apply, hf0, hf1]

lemma lb1_df_big (n k p : ℕ) (hp : p.Prime) (hpn : n < p) :
    (n.descFactorial (k + 1)).factorization p = 0 := by
  by_cases hk : k + 1 ≤ n
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h1 : n.descFactorial (k + 1) ∣ n.factorial := by
      refine ⟨(n - (k + 1)).factorial, ?_⟩
      rw [mul_comm]; exact (Nat.factorial_mul_descFactorial hk).symm
    have := (hp.dvd_factorial).1 (hd.trans h1)
    omega
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R32.H1 := by
  have hsq : ∀ n p : ℕ, 6 < p → n < 3 * p → n < p ^ 2 := by
    intro n p hp hn
    rw [pow_two]
    have : 7 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    omega
  refine ⟨fun k n p hp6 hp h1 h2 => ⟨lb1h_cb n p hp6 hp h1 h2,
    fun hk => lb1h_df n k p hp hk (hsq n p hp6 h2)⟩, ?_⟩
  intro k n hkn
  have hk : k < n := lt_of_le_of_lt (le_max_left _ _) hkn
  have h6 : 6 < n := lt_of_le_of_lt (le_max_right _ _) hkn
  have hD : n.descFactorial (k + 1) ≠ 0 := by
    intro h; rw [Nat.descFactorial_eq_zero_iff_lt] at h; omega
  have hC : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have zero_of : ∀ p : ℕ, p.Prime → (n.centralBinom).factorization p = 0 →
      n.descFactorial (k + 1) ∣ n.centralBinom → ¬ p ∣ n.descFactorial (k + 1) := by
    intro p hp hz hdvd hpd
    have hle := (Nat.factorization_le_iff_dvd hD hC).mpr hdvd p
    have := hp.factorization_pos_of_dvd hD hpd
    omega
  constructor
  · intro hdvd
    refine ⟨fun p _ _ => (Nat.factorization_le_iff_dvd hD hC).mpr hdvd p, ?_, ?_⟩
    · intro p hp h3 hpn
      apply zero_of p hp _ hdvd
      rw [lb1_cbA n p (by omega) hp hpn (by omega), if_neg (by omega)]
    · intro p hp6 hp h2p h5
      apply zero_of p hp _ hdvd
      rw [lb1h_cb n p hp6 hp h2p (by omega), if_neg (by omega)]
  · rintro ⟨hA, hB, hCc⟩
    rw [← Nat.factorization_prime_le_iff_dvd hD hC]
    intro p hp
    by_cases hM : p ≤ max (max k 6) (n / 3)
    · exact hA p hp hM
    push Not at hM
    have hpk : k < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have hp6 : 6 < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    have hn3 : n < 3 * p := by
      have := lt_of_le_of_lt (le_max_right _ _) hM
      omega
    have hzero : ¬ p ∣ n.descFactorial (k + 1) → (n.descFactorial (k + 1)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd
    by_cases hpn : n < p
    · rw [lb1_df_big n k p hp hpn]; exact Nat.zero_le _
    push Not at hpn
    by_cases h2p : n < 2 * p
    · rw [lb1_cbA n p (by omega) hp hpn h2p]
      split_ifs with h3
      · exact lb1h_df n k p hp hpk (hsq n p hp6 hn3)
      · rw [hzero (hB p hp (by omega) hpn)]
    · push Not at h2p
      rw [lb1h_cb n p hp6 hp h2p hn3]
      split_ifs with h5
      · exact lb1h_df n k p hp hpk (hsq n p hp6 hn3)
      · rw [hzero (hCc p hp6 hp h2p (by omega))]
