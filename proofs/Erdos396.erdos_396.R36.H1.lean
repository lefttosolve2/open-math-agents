import OMAReductions.R_Erdos396_erdos_396_R36
import Mathlib

-- Step Erdos396.erdos_396.R36.H1: hypothesis H1 of reduction Erdos396.erdos_396.R36
-- Kummer (factorization_choose' with b = 3) gives the two-carry law; the rest is bookkeeping.

namespace OMA.E396R36H1

theorem two_carry (n p : ℕ) (hp : p.Prime) (h3 : 2 * n < p ^ 3) :
    (n.centralBinom).factorization p =
      (if p ≤ 2 * (n % p) then 1 else 0) + (if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ¬ p ≤ 2 * (0 % p) := by simp [hp.pos.ne']
    have h2 : ¬ p ^ 2 ≤ 2 * (0 % p ^ 2) := by simp [hp.pos.ne']
    rw [if_neg h1, if_neg h2]
    simp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (b := 3) (Nat.log_lt_of_lt_pow (by omega) (by omega))]
  have hI : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hI, Finset.card_filter, Finset.sum_pair (by norm_num)]
  simp only [pow_one, ← two_mul]

theorem dvd_desc (n p : ℕ) (hp : p.Prime) :
    ∀ k, p ∣ n.descFactorial k → ∃ i < k, p ∣ n - i := by
  intro k
  induction k with
  | zero => intro h; simp at h; exact absurd h hp.ne_one
  | succ k ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h1
    · exact ⟨k, by omega, h1⟩
    · obtain ⟨i, hi, hd⟩ := ih h1
      exact ⟨i, by omega, hd⟩

theorem part2 (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hk : 2 * k < p) (h3 : 2 * n < p ^ 3) :
    (p ∣ n.descFactorial (k + 1) →
      (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      (p ∣ n.descFactorial (k + 1) →
        ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2))) := by
  have hD0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hcb : p ∣ n.descFactorial (k + 1) →
      (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0 := by
    intro hd
    obtain ⟨i, hi, c, hc⟩ := dvd_desc n p hp (k + 1) hd
    have hmod : n % p = i := by
      have e : n = i + p * c := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [two_carry n p hp h3, hmod, if_neg (by omega), zero_add]
  refine ⟨hcb, ?_⟩
  by_cases hd : p ∣ n.descFactorial (k + 1)
  · have h1 := (hp.dvd_iff_one_le_factorization hD0).mp hd
    rw [hcb hd, hp.pow_dvd_iff_le_factorization hD0]
    simp only [hd, true_implies]
    split_ifs with h
    · simp only [h, and_true]; omega
    · simp only [h, and_false, iff_false]; omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact iff_of_true (Nat.zero_le _) (fun h => absurd h hd)

end OMA.E396R36H1

open OMA.E396R36H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R36.H1 := by
  refine ⟨two_carry, part2, ?_⟩
  intro k n hkn
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hc0 : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  constructor
  · intro h
    have hle := (Nat.factorization_le_iff_dvd hd0 hc0).mpr h
    refine ⟨fun p _ _ => hle p, ?_⟩
    intro p hp hk h3
    exact (part2 k n p hkn hp hk h3).2.mp (hle p)
  · rintro ⟨hsub, hsup⟩
    refine (Nat.factorization_le_iff_dvd hd0 hc0).mp ?_
    rw [Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · by_cases hc : p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n
      · exact hsub p hp hc
      · push Not at hc
        exact (part2 k n p hkn hp hc.1 hc.2).2.mpr (hsup p hp hc.1 hc.2)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
