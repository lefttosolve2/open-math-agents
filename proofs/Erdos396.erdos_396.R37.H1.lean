import OMAReductions.R_Erdos396_erdos_396_R37
import Mathlib

/-! Two base-`p` digits. If `m * p ≤ n < (m + 1) * p` and `2 * (m + 1) ≤ p`, then `2 * n < p ^ 2`,
so Kummer's count (`Nat.factorization_choose'` with bound 2) sees only the carry of the last digit
`n % p = n - m * p`, which happens exactly when `(2 * m + 1) * p ≤ 2 * n`. The factors
`n, n - 1, ..., n - k` are positive and below `p ^ 2`, and since `k < p` at most one of them is a
multiple of `p`; so `p ^ 2` does not divide their product. For a prime `p` above the cutoff `B`
we have `k < p`, `2 * (M + 1) < p` and `n < (M + 1) * p`, so `m = n / p ≤ M`: either `p > n` and
`p` does not divide the product, or `p` lies in the `m`-th octave, where the band condition is
exactly the failure of the carry. -/

namespace E396R37H1

theorem cb_band (m n p : ℕ) (hp : p.Prime) (h2 : 2 * (m + 1) ≤ p)
    (h3 : m * p ≤ n) (h4 : n < (m + 1) * p) :
    (n.centralBinom).factorization p = if (2 * m + 1) * p ≤ 2 * n then 1 else 0 := by
  have e1 : (m + 1) * p = m * p + p := by ring
  have e2 : (2 * m + 1) * p = 2 * (m * p) + p := by ring
  have e3 : 2 * (m + 1) * p = 2 * (m * p) + 2 * p := by ring
  have hpp : 2 * (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p h2
  have hlog : Nat.log p (n + n) < 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · rw [← two_mul]
      exact Nat.log_lt_of_lt_pow (by omega) (by rw [pow_two]; omega)
  have hr : n % p = n - m * p := by
    have hlt : n - m * p < p := by omega
    calc n % p = ((n - m * p) + p * m) % p := by rw [Nat.mul_comm p m, Nat.sub_add_cancel h3]
      _ = n - m * p := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul n, Nat.factorization_choose' hp hlog]
  have hI : Finset.Ico 1 2 = {1} := by decide
  rw [hI, Finset.filter_singleton, pow_one, hr]
  split_ifs <;> simp <;> omega

theorem dfne {k n : ℕ} (hkn : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

theorem desc_le_one (k n p : ℕ) (hp : p.Prime) (hkn : k < n) (hkp : k < p) (hn : n < p * p) :
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  by_contra hc
  push_neg at hc
  have h2 : p ^ 2 ∣ n.descFactorial (k + 1) :=
    (hp.pow_dvd_iff_le_factorization (dfne hkn)).mpr (by omega)
  have h1 : p ∣ n.descFactorial (k + 1) := (dvd_pow_self p two_ne_zero).trans h2
  rw [Nat.descFactorial_eq_prod_range] at h1 h2
  obtain ⟨i, hi, hdi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h1
  rw [← Finset.mul_prod_erase _ _ hi] at h2
  have hrest : ¬ p ∣ ∏ j ∈ (Finset.range (k + 1)).erase i, (n - j) := by
    intro hr
    obtain ⟨j, hj, hdj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hr
    rw [Finset.mem_erase, Finset.mem_range] at hj
    rw [Finset.mem_range] at hi
    rcases Nat.lt_or_gt_of_ne hj.1 with h | h
    · rw [show n - j = (n - i) + (i - j) by omega] at hdj
      have hd := (Nat.dvd_add_right hdi).mp hdj
      have := Nat.le_of_dvd (by omega) hd
      omega
    · rw [show n - i = (n - j) + (j - i) by omega] at hdi
      have hd := (Nat.dvd_add_right hdj).mp hdi
      have := Nat.le_of_dvd (by omega) hd
      omega
  have hcop : Nat.Coprime (p ^ 2) (∏ j ∈ (Finset.range (k + 1)).erase i, (n - j)) :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hrest)
  have h3 : p ^ 2 ∣ n - i := hcop.dvd_of_dvd_mul_right h2
  rw [Finset.mem_range] at hi
  have := Nat.le_of_dvd (by omega) h3
  rw [pow_two] at this
  omega

theorem not_dvd_small (k n p : ℕ) (hp : p.Prime) (hkn : k < n) (hnp : n < p) :
    ¬ p ∣ n.descFactorial (k + 1) := by
  intro hd
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i, hi, hdi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  rw [Finset.mem_range] at hi
  have := Nat.le_of_dvd (by omega) hdi
  omega

theorem part1 (m k n p : ℕ) (hm : 1 ≤ m) (hkn : k < n) (hp : p.Prime) (h2 : 2 * (m + 1) ≤ p)
    (hkp : k < p) (h3 : m * p ≤ n) (h4 : n < (m + 1) * p) :
    (n.centralBinom).factorization p = (if (2 * m + 1) * p ≤ 2 * n then 1 else 0) ∧
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  have hpp : (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  exact ⟨cb_band m n p hp h2 h3 h4, desc_le_one k n p hp hkn hkp (by omega)⟩

end E396R37H1

open E396R37H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R37.H1 := by
  refine ⟨part1, ?_⟩
  intro M k n hM hkn B
  have hB : B = max (max k (2 * (M + 1))) (n / (M + 1)) := rfl
  rw [← Nat.factorization_le_iff_dvd (dfne hkn) (Nat.centralBinom_ne_zero n), Finsupp.le_def]
  constructor
  · intro h
    refine ⟨?_, fun p _ _ => h p⟩
    intro m hm1 hmM p hp hBp hmp hnp hd
    rw [hB, max_lt_iff, max_lt_iff] at hBp
    obtain ⟨⟨_, h2p⟩, _⟩ := hBp
    have e1 : (m + 1) * p = m * p + p := by ring
    have e2 : (2 * m + 1) * p = 2 * (m * p) + p := by ring
    have hcb := cb_band m n p hp (by omega) hmp (by omega)
    rw [if_neg (by omega)] at hcb
    have hv := h p
    rw [hcb] at hv
    have h1 : 1 ≤ (n.descFactorial (k + 1)).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization (dfne hkn), pow_one]; exact hd
    omega
  · rintro ⟨hforb, hlow⟩ p
    by_cases hp : p.Prime
    · by_cases hpB : p ≤ B
      · exact hlow p hp hpB
      · push_neg at hpB
        rw [hB, max_lt_iff, max_lt_iff] at hpB
        obtain ⟨⟨hkp, h2p⟩, hnq⟩ := hpB
        have hnM : n < p * (M + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp hnq
        obtain ⟨m, hm⟩ : ∃ m, m = n / p := ⟨_, rfl⟩
        have hdm := Nat.div_add_mod n p
        have hml := Nat.mod_lt n hp.pos
        rw [← hm, Nat.mul_comm] at hdm
        have hlo : m * p ≤ n := by omega
        have hhi : n < m * p + p := by omega
        rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · rw [hm0, zero_mul, zero_add] at hhi
          exact (Nat.factorization_eq_zero_of_not_dvd (not_dvd_small k n p hp hkn hhi)).le.trans
            (Nat.zero_le _)
        · have hmM : m ≤ M := by
            by_contra hc
            push_neg at hc
            have : (M + 1) * p ≤ m * p := Nat.mul_le_mul_right p (show M + 1 ≤ m by omega)
            rw [Nat.mul_comm] at this
            omega
          have e1 : (m + 1) * p = m * p + p := by ring
          have hpp : (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
          have hcb := cb_band m n p hp (by omega) hlo (by omega)
          rw [hcb]
          split_ifs with hc
          · exact desc_le_one k n p hp hkn hkp (by omega)
          · push_neg at hc
            have hnd := hforb m hm0 hmM p hp
              (by rw [hB, max_lt_iff, max_lt_iff]; exact ⟨⟨hkp, h2p⟩, hnq⟩) hlo hc
            exact (Nat.factorization_eq_zero_of_not_dvd hnd).le
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
