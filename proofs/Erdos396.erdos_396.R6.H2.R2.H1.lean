import OMAReductions.R_Erdos396_erdos_396_R6_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R6.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R6.H2.R2
-- Credit: @futurum-dev

/-! By Kummer (Nat.factorization_choose') p divides C(2n, n) iff there is a carry position j >= 1 with
p^j <= 2 (n mod p^j), and a carry position exists iff some base-p digit d of n has p <= 2 d. -/

theorem carry_iff_digit_aux (p q : ℕ) (hp : 1 < p) :
    (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)) ↔ ∃ r : ℕ, p ≤ 2 * ((q / p ^ r) % p) := by
  constructor
  · rintro ⟨j, hj1, hj⟩
    induction j with
    | zero => omega
    | succ j ih =>
      have hpos : 0 < p ^ j := Nat.pow_pos (by omega)
      rw [Nat.mod_pow_succ, pow_succ] at hj
      by_cases h : 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)
      · exact ih h.1 h.2
      · refine ⟨j, ?_⟩
        have hlt : 2 * (q % p ^ j) < p ^ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simp [Nat.mod_one]
          · by_contra hc
            exact h ⟨hj0, by omega⟩
        by_contra hd
        have hd' : 2 * (q / p ^ j % p) + 1 ≤ p := by omega
        have h3 := Nat.mul_le_mul_left (p ^ j) hd'
        nlinarith
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, by omega, ?_⟩
    rw [Nat.mod_pow_succ, pow_succ]
    have h3 := Nat.mul_le_mul_left (p ^ r) hr
    nlinarith [Nat.zero_le (q % p ^ r)]

theorem kummer_carry_aux (q p : ℕ) (hp : p.Prime) (hdvd : p ∣ q.centralBinom) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j) := by
  have key := Nat.factorization_choose' (p := p) (n := q) (k := q)
    (b := Nat.log p (q + q) + 1) hp (by omega)
  have hpos : 0 < ((q + q).choose q).factorization p := by
    have h1 : 0 < q.centralBinom.factorization p :=
      hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) hdvd
    rwa [Nat.centralBinom_eq_two_mul_choose, show 2 * q = q + q from two_mul q] at h1
  rw [key] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  exact ⟨j, hj.1.1, by omega⟩

theorem carry_dvd_central_aux (n p : ℕ) (hp : p.Prime)
    (h : ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) : p ∣ n.centralBinom := by
  obtain ⟨j, hj1, hj⟩ := h
  have key2 := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := max (Nat.log p (n + n) + 1) (j + 1)) hp (by omega)
  have hmem : j ∈ (Finset.Ico 1 (max (Nat.log p (n + n) + 1) (j + 1))).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, by
      show p ^ j ≤ n % p ^ j + n % p ^ j
      omega⟩
  have hfac : 1 ≤ ((n + n).choose n).factorization p := by
    rw [key2]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.dvd_of_factorization_pos (by omega)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R2.H1 := by
  intro p n hp
  rw [← carry_iff_digit_aux p n hp.one_lt]
  exact ⟨fun h => kummer_carry_aux n p hp h, fun h => carry_dvd_central_aux n p hp h⟩
