import OMAReductions.R_Erdos396_erdos_396_R36
import Mathlib

-- READY step Erdos396.erdos_396.R36.H1 | PR 129119 | by LB3 (claude-code, claude-opus-5-5)


namespace LB3k36

lemma modk (n p k : ℕ) (hp : p.Prime) (hk : k < n) (h2k : 2 * k < p)
    (hd : p ∣ n.descFactorial (k + 1)) : n % p ≤ k := by
  induction k with
  | zero =>
    rw [Nat.descFactorial_one] at hd
    simp [Nat.mod_eq_zero_of_dvd hd]
  | succ k ih =>
    rw [Nat.descFactorial_succ] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · have hm : (n - (k + 1)) % p = 0 := Nat.mod_eq_zero_of_dvd h
      have : n = (n - (k + 1)) + (k + 1) := by omega
      rw [this, Nat.add_mod, hm, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    · have := ih (by omega) (by omega) h
      omega

lemma vC3 (n p : ℕ) (hp : p.Prime) (h : 2 * n < p ^ 3) :
    (n.centralBinom).factorization p = (if p ≤ 2 * (n % p) then 1 else 0) + (if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) := by
  have hb : Nat.log p (2 * n) < 3 := by
    rcases Nat.eq_zero_or_pos (2 * n) with h0 | h0
    · rw [h0]; simp
    · exact Nat.log_lt_of_lt_pow h0.ne' h
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) hb,
    show 2 * n - n = n by omega, Finset.card_filter]
  rw [show Finset.Ico 1 3 = {1, 2} from rfl, Finset.sum_pair (by norm_num)]
  simp only [pow_one, ← two_mul]

lemma partB (k n p : ℕ) (hk : k < n) (hp : p.Prime) (h2k : 2 * k < p) (h3 : 2 * n < p ^ 3) :
    (p ∣ n.descFactorial (k + 1) → (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) ∧ ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔ (p ∣ n.descFactorial (k + 1) → ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2))) := by
  have hD : n.descFactorial (k + 1) ≠ 0 := by
    intro h0; rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega
  have b1 : p ∣ n.descFactorial (k + 1) → (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0 := by
    intro hd
    have := modk n p k hp hk h2k hd
    rw [vC3 n p hp h3, if_neg (by omega), zero_add]
  refine ⟨b1, ?_⟩
  by_cases hd : p ∣ n.descFactorial (k + 1)
  · rw [b1 hd]
    have h1 : 1 ≤ (n.descFactorial (k + 1)).factorization p := (hp.dvd_iff_one_le_factorization hD).mp hd
    have h2 : p ^ 2 ∣ n.descFactorial (k + 1) ↔ 2 ≤ (n.descFactorial (k + 1)).factorization p :=
      hp.pow_dvd_iff_le_factorization hD
    split_ifs with hc
    · constructor
      · intro hle _; exact ⟨fun h => by have := h2.mp h; omega, hc⟩
      · intro hr; have := (hr hd).1; rw [h2] at this; omega
    · constructor
      · intro hle; omega
      · intro hr; exact absurd (hr hd).2 hc
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact ⟨fun _ h => absurd h hd, fun _ => Nat.zero_le _⟩

theorem solH1 : (∀ n p : ℕ, p.Prime → 2 * n < p ^ 3 → (n.centralBinom).factorization p = (if p ≤ 2 * (n % p) then 1 else 0) + (if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0)) ∧ (∀ k n p : ℕ, k < n → p.Prime → 2 * k < p → 2 * n < p ^ 3 → (p ∣ n.descFactorial (k + 1) → (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) ∧ ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔ (p ∣ n.descFactorial (k + 1) → ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2)))) ∧ (∀ k n : ℕ, k < n → (n.descFactorial (k + 1) ∣ n.centralBinom ↔ ((∀ p : ℕ, p.Prime → (p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n) → (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧ ∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 3 → p ∣ n.descFactorial (k + 1) → ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2)))) := by
  refine ⟨fun n p hp h => vC3 n p hp h, fun k n p hk hp h2k h3 => partB k n p hk hp h2k h3, ?_⟩
  intro k n hk
  have hD : n.descFactorial (k + 1) ≠ 0 := by
    intro h0; rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega
  rw [← Nat.factorization_le_iff_dvd hD (Nat.centralBinom_ne_zero n)]
  constructor
  · intro hle
    exact ⟨fun p _ _ => hle p, fun p hp h2k h3 => ((partB k n p hk hp h2k h3).2.mp (hle p))⟩
  · rintro ⟨h1, h2⟩ p
    by_cases hp : p.Prime
    · by_cases hs : p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n
      · exact h1 p hp hs
      · push Not at hs
        exact (partB k n p hk hp hs.1 hs.2).2.mpr (h2 p hp hs.1 hs.2)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

end LB3k36

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R36.H1 := LB3k36.solH1
