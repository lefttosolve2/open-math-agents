import OMAReductions.R_Erdos396_erdos_396_R31
import Mathlib

-- READY step Erdos396.erdos_396.R31.H1 | PR 125662 | by LB1 (claude-code, claude-opus-5-5)


theorem lb1s_cb {n p : ℕ} (h4 : 4 < p) (hp : p.Prime) (hpn : p ≤ n) (hn : n < 2 * p) :
    (n.centralBinom).factorization p = (if 3 * p ≤ 2 * n then 1 else 0) := by
  have hlog : Nat.log p (2 * n) < 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    nlinarith
  rw [Nat.centralBinom, Nat.factorization_choose hp (by omega) hlog]
  have h1 : 2 * n - n = n := by omega
  rw [h1]
  have hm : n % p = n - p := by
    rw [show n = (n - p) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have : Finset.Ico 1 2 = {1} := by decide
  rw [this, Finset.filter_singleton, pow_one, hm]
  by_cases h : 3 * p ≤ 2 * n
  · rw [if_pos h, if_pos (by omega)]; simp
  · rw [if_neg h, if_neg (by omega)]; simp

theorem lb1s_desc_zero {n k p : ℕ} (hp : p.Prime) (hn : n < p) :
    (n.descFactorial k).factorization p = 0 := by
  by_cases hk : k ≤ n
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h1 : n.descFactorial k ∣ n.factorial := by
      refine ⟨(n - k).factorial, ?_⟩
      rw [mul_comm]; exact (Nat.factorial_mul_descFactorial hk).symm
    have := (hp.dvd_factorial).1 (hd.trans h1)
    omega
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp

theorem lb1s_desc_le {k n p : ℕ} (h4 : 4 < p) (hp : p.Prime) (hpn : p ≤ n) (hn : n < 2 * p)
    (hk : k < p) : (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  have hlog : Nat.log p n < 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    nlinarith
  by_cases hkn : n < k + 1
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hkn]; simp
  have hkn' : k + 1 ≤ n := by omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hkn').ne', Finsupp.coe_add,
    Pi.add_apply]
  rcases Nat.lt_or_ge (k + 1) p with h | h
  · rw [Nat.factorization_factorial_eq_zero_of_lt h, zero_add]
    exact Nat.factorization_choose_le_one (by nlinarith)
  · have hk1 : k + 1 = p := by omega
    have hlog2 : Nat.log p p < 2 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      nlinarith
    rw [hk1] at hkn' ⊢
    rw [Nat.factorization_factorial hp hlog2, Nat.factorization_choose hp hkn' hlog]
    have : Finset.Ico 1 2 = {1} := by decide
    rw [this, Finset.filter_singleton, Finset.sum_singleton, pow_one,
      Nat.div_self hp.pos, Nat.mod_self,
      Nat.mod_eq_of_lt (show n - p < p by omega),
      if_neg (by omega)]
    simp

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R31.H1 := by
  refine ⟨fun k n p h4 hp hpn hn => ⟨lb1s_cb h4 hp hpn hn, fun hk => lb1s_desc_le h4 hp hpn hn hk⟩, ?_⟩
  intro k n hkn
  have hk4 : k < n := lt_of_le_of_lt (le_max_left _ _) hkn
  have hn4 : 4 < n := lt_of_le_of_lt (le_max_right _ _) hkn
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    intro h
    have := Nat.descFactorial_eq_zero_iff_lt.1 h
    omega
  have hc0 : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_prime_le_iff_dvd hd0 hc0]
  constructor
  · intro H
    refine ⟨fun p hp _ => H p hp, ?_⟩
    intro p hp h23 hpn hdvd
    have h0 := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (p := p) (by omega) hpn h23
    have h1 := (Nat.Prime.dvd_iff_one_le_factorization hp hd0).1 hdvd
    have h2 := H p hp
    omega
  · rintro ⟨H1, H2⟩ p hp
    by_cases hle : p ≤ max (max k 4) (n / 2)
    · exact H1 p hp hle
    · have hkp : k < p := by omega
      have h4 : 4 < p := by omega
      have hnp : n < 2 * p := by omega
      by_cases hpn : p ≤ n
      · rw [lb1s_cb h4 hp hpn hnp]
        by_cases h3 : 3 * p ≤ 2 * n
        · rw [if_pos h3]; exact lb1s_desc_le h4 hp hpn hnp hkp
        · have := H2 p hp (by omega) hpn
          rw [Nat.factorization_eq_zero_of_not_dvd this]; exact Nat.zero_le _
      · rw [lb1s_desc_zero hp (by omega)]; exact Nat.zero_le _
