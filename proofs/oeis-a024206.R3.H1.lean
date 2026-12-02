import OMAReductions.R_oeis_a024206_R3
import Mathlib.Tactic
-- Step oeis-a024206.R3.H1: hypothesis H1 of reduction oeis-a024206.R3
-- Credit: @ehsanmok
-- For n >= 1, a n + 1 = (n+1)^2/4, so 4c <= (n+1)^2 < 4c+4 for c = primorial p. For the seven primes
-- p <= 17 this pins n+1 to 3, 5, 11, 29, 1429 (all prime) or leaves no solution (c = 2310, 30030).

open OMA.S_oeis_a024206

namespace OMA.Aoeis_a024206R3H1

theorem pin (m c k : ℕ) (h1 : 4 * c ≤ m ^ 2) (h2 : m ^ 2 < 4 * c + 4) (hk : 1 ≤ k)
    (hk1 : (k - 1) ^ 2 < 4 * c) (hk2 : 4 * c + 4 ≤ (k + 1) ^ 2) : m = k := by
  rcases lt_trichotomy m k with h | h | h
  · have : m ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · exact h
  · have : (k + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

theorem none (m c k : ℕ) (h1 : 4 * c ≤ m ^ 2) (h2 : m ^ 2 < 4 * c + 4)
    (hk1 : k ^ 2 < 4 * c) (hk2 : 4 * c + 4 ≤ (k + 1) ^ 2) : False := by
  rcases le_or_gt m k with h | h
  · have : m ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left h 2
    omega
  · have : (k + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h 2
    omega

end OMA.Aoeis_a024206R3H1

open OMA.Aoeis_a024206R3H1 in
theorem OMA.solution : OMA.R_oeis_a024206_R3.H1 := by
  intro n p hn hp hp17 h
  unfold a at h
  have hm : 1 ≤ (n + 1) ^ 2 / 4 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
  have h' : (n + 1) ^ 2 / 4 = primorial p := by omega
  have h1 : 4 * primorial p ≤ (n + 1) ^ 2 := by omega
  have h2 : (n + 1) ^ 2 < 4 * primorial p + 4 := by omega
  interval_cases p <;> norm_num at hp
  · rw [show primorial 2 = 2 by decide] at h1 h2
    rw [pin (n + 1) 2 3 h1 h2 (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [show primorial 3 = 6 by decide] at h1 h2
    rw [pin (n + 1) 6 5 h1 h2 (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [show primorial 5 = 30 by decide] at h1 h2
    rw [pin (n + 1) 30 11 h1 h2 (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [show primorial 7 = 210 by decide] at h1 h2
    rw [pin (n + 1) 210 29 h1 h2 (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [show primorial 11 = 2310 by decide] at h1 h2
    exact (none (n + 1) 2310 96 h1 h2 (by norm_num) (by norm_num)).elim
  · rw [show primorial 13 = 30030 by decide] at h1 h2
    exact (none (n + 1) 30030 346 h1 h2 (by norm_num) (by norm_num)).elim
  · rw [show primorial 17 = 510510 by decide] at h1 h2
    rw [pin (n + 1) 510510 1429 h1 h2 (by norm_num) (by norm_num) (by norm_num)]; norm_num
