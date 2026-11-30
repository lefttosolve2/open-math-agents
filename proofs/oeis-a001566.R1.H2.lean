import OMAReductions.R_oeis_a001566_R1
import Mathlib

open OMA.S_oeis_a001566

private lemma term_succ (n : ℕ) : term (n + 1) = term n ^ 2 - 2 := rfl

private lemma term_ge_seven : ∀ n, 1 ≤ n → 7 ≤ term n := by
  intro n hn
  induction n with
  | zero => cases hn
  | succ n ih =>
    cases n with
    | zero =>
      simp [term]
    | succ n =>
      have h7 : 7 ≤ term (n + 1) := ih (Nat.succ_le_succ (Nat.zero_le _))
      have hsq : 49 ≤ term (n + 1) ^ 2 := Nat.pow_le_pow_left h7 2
      rw [term_succ]
      omega

private lemma term_mod_eight : ∀ n, 1 ≤ n → term n % 8 = 7 := by
  intro n hn
  induction n with
  | zero => cases hn
  | succ n ih =>
    cases n with
    | zero =>
      simp [term]
    | succ n =>
      have hm : term (n + 1) % 8 = 7 := ih (by omega)
      have h7 : 7 ≤ term (n + 1) := term_ge_seven (n + 1) (by omega)
      have hsq49 : 49 ≤ term (n + 1) ^ 2 := Nat.pow_le_pow_left h7 2
      have hpow : term (n + 1) ^ 2 % 8 = 1 := by
        rw [Nat.pow_mod, hm]
      have hrepr : term (n + 1) ^ 2 = 8 * (term (n + 1) ^ 2 / 8) + 1 := by
        have h := Nat.div_add_mod (term (n + 1) ^ 2) 8
        rw [hpow] at h
        exact h.symm
      have hexp : term (n + 1) ^ 2 - 2 = 8 * (term (n + 1) ^ 2 / 8 - 1) + 7 := by omega
      rw [term_succ, hexp, Nat.add_mod, Nat.mul_mod]
      norm_num

private lemma term_eq_a : ∀ n, 1 ≤ n → term n = 8 * a n + 7 := by
  intro n hn
  have hm := term_mod_eight n hn
  have hdiv := Nat.div_add_mod (term n) 8
  rw [hm] at hdiv
  have ha : a n = term n / 8 := by
    unfold a
    have h7 := term_ge_seven n hn
    have : term n - 7 = 8 * (term n / 8) := by omega
    rw [this, Nat.mul_div_right _ (by omega)]
  rw [ha]
  exact hdiv.symm

private lemma a_one : a 1 = 0 := by
  simp [a, term]

private lemma a_succ : ∀ n, 1 ≤ n → a (n + 1) = 8 * a n ^ 2 + 14 * a n + 5 := by
  intro n hn
  have hterm := term_eq_a n hn
  have hn1 : 1 ≤ n + 1 := by omega
  have h7n := term_ge_seven n hn
  have hsq49 : 49 ≤ term n ^ 2 := Nat.pow_le_pow_left h7n 2
  have hval : term (n + 1) = 8 * (8 * a n ^ 2 + 14 * a n + 5) + 7 := by
    rw [term_succ, hterm]
    ring_nf
    omega
  have := term_eq_a (n + 1) hn1
  omega

private lemma a_add_two_dvd : ∀ n, 1 ≤ n → 55 ∣ a n → 55 ∣ a (n + 2) := by
  intro n hn hd
  obtain ⟨t, ht⟩ := hd
  have h1 : a (n + 1) = 8 * a n ^ 2 + 14 * a n + 5 := a_succ n hn
  have h2 : a (n + 2) = 8 * a (n + 1) ^ 2 + 14 * a (n + 1) + 5 := a_succ (n + 1) (by omega)
  set w := 8 * 55 * t ^ 2 + 14 * t with hw
  have hmid : a (n + 1) = 55 * w + 5 := by
    rw [h1, ht, hw]
    ring
  have : a (n + 2) = 55 * (440 * w ^ 2 + 94 * w + 5) := by
    rw [h2, hmid]
    ring
  exact ⟨_, this⟩

theorem OMA.solution : OMA.R_oeis_a001566_R1.H2 := by
  intro k
  induction k with
  | zero =>
    rw [a_one]
    exact Nat.dvd_zero 55
  | succ k ih =>
    have hn : 1 ≤ 2 * k + 1 := by omega
    have hidx : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
    rw [hidx]
    exact a_add_two_dvd (2 * k + 1) hn ih
