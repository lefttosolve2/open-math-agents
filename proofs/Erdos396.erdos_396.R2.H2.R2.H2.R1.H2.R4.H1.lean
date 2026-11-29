import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4
-- Credit: @perturbedmuffin
-- Base p digit arithmetic: n mod p^(r+1) = n mod p^r + p^r d_r, and (2n)/m - 2(n/m) is the carry indicator.

namespace CarryDigits

/-- The j-th term of the Legendre difference is the carry indicator. -/
theorem carry_term (n m : ℕ) (hm : 0 < m) :
    (2 * n) / m - 2 * (n / m) = if m ≤ 2 * (n % m) then 1 else 0 := by
  have h1 : 2 * n = m * (2 * (n / m)) + 2 * (n % m) := by
    calc 2 * n = 2 * (m * (n / m) + n % m) := by rw [Nat.div_add_mod]
      _ = m * (2 * (n / m)) + 2 * (n % m) := by ring
  have hr : n % m < m := Nat.mod_lt n hm
  rw [h1, Nat.mul_add_div hm]
  split_ifs with h
  · have e : 2 * (n % m) / m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e]
    omega
  · have e : 2 * (n % m) / m = 0 := Nat.div_eq_of_lt (by omega)
    rw [e]
    omega

/-- Counting carries equals summing the Legendre differences, over any index set. -/
theorem card_carries (n p : ℕ) (hp : p.Prime) (I : Finset ℕ) :
    (I.filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card
      = ∑ j ∈ I, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [carry_term n (p ^ j) (pow_pos hp.pos j)]

/-- A digit at least p/2 at position r produces a carry at level r + 1. -/
theorem carry_of_digit (n p r : ℕ) (h : p ≤ 2 * ((n / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  rw [pow_succ, Nat.mod_mul]
  have h2 := Nat.mul_le_mul_left (p ^ r) h
  have e : p ^ r * (2 * (n / p ^ r % p)) = 2 * (p ^ r * (n / p ^ r % p)) := by ring
  rw [e] at h2
  exact h2.trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))

/-- A carry at some level at least 2, with no carry at level 1, comes from a digit above p/2. -/
theorem digit_of_carry (n p : ℕ) (hodd : p % 2 = 1) (h1 : 2 * (n % p) < p) :
    ∀ j : ℕ, p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) → ∃ r : ℕ, 1 ≤ r ∧ p < 2 * ((n / p ^ r) % p) := by
  intro j
  induction j with
  | zero =>
    intro h
    rw [zero_add, pow_one] at h
    omega
  | succ j ih =>
    intro h
    by_cases hd : p < 2 * ((n / p ^ (j + 1)) % p)
    · exact ⟨j + 1, by omega, hd⟩
    · apply ih
      have hd' : 2 * ((n / p ^ (j + 1)) % p) + 1 ≤ p := by omega
      rw [pow_succ, Nat.mod_mul] at h
      have h3 : 2 * (p ^ (j + 1) * (n / p ^ (j + 1) % p)) + p ^ (j + 1) ≤ p ^ (j + 1) * p := by
        calc 2 * (p ^ (j + 1) * (n / p ^ (j + 1) % p)) + p ^ (j + 1)
            = p ^ (j + 1) * (2 * (n / p ^ (j + 1) % p) + 1) := by ring
          _ ≤ p ^ (j + 1) * p := Nat.mul_le_mul_left _ hd'
      linarith

/-- Among k + 1 consecutive integers below a prime p > k + 1 at most one is divisible by p. -/
theorem sum_single (n k p : ℕ) (hkn : k < n) (hkp : k + 1 < p) :
    ∃ i ≤ k, ∑ j ∈ Finset.range (k + 1), padicValNat p (n - j) = padicValNat p (n - i) := by
  by_cases h : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i, hi, hpi⟩ := h
    refine ⟨i, hi, Finset.sum_eq_single i ?_ ?_⟩
    · intro j hj hji
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply padicValNat.eq_zero_of_not_dvd
      intro hpj
      rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
      · have hd : p ∣ (n - j) - (n - i) := Nat.dvd_sub hpj hpi
        have e : (n - j) - (n - i) = i - j := by omega
        rw [e] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      · have hd : p ∣ (n - i) - (n - j) := Nat.dvd_sub hpi hpj
        have e : (n - i) - (n - j) = j - i := by omega
        rw [e] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
    · intro hi'
      exact absurd (Finset.mem_range.mpr (by omega)) hi'
  · push_neg at h
    refine ⟨0, Nat.zero_le k, ?_⟩
    rw [Finset.sum_eq_zero (fun j hj =>
      padicValNat.eq_zero_of_not_dvd (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))]
    exact (padicValNat.eq_zero_of_not_dvd (h 0 (Nat.zero_le k))).symm

end CarryDigits

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4.H1 := by
  intro n p hp hp2 h1
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  constructor
  · rintro ⟨j, hj, hc⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact CarryDigits.digit_of_carry n p hodd h1 i hc
  · rintro ⟨r, hr, hd⟩
    exact ⟨r + 1, by omega, CarryDigits.carry_of_digit n p r hd.le⟩
