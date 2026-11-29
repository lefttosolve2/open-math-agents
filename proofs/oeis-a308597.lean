import OMAStatements.S_oeis_a308597
import Mathlib

-- Problem: A308597 disproof at n = 1217712376 (Resta). If n = T(a) + T(b) + 2^c 5^d then
-- 4(n - 2^c 5^d) + 1 = (a+b+1)^2 + (b-a)^2 is a sum of two squares, so every prime q = 3 mod 4
-- divides it to an even power. For each of the 62 values 2^c 5^d <= n one of the 22 primes below
-- divides 4(n - 2^c 5^d) + 1 to an odd power: a kernel check of padicValNat.

namespace OMA.Sonnet_308597
open OMA.S_oeis_a308597

def qs : List ℕ := [3, 7, 11, 19, 23, 31, 43, 47, 67, 79, 107, 211, 251, 311, 419, 619, 743, 1091, 1231, 1303, 8779, 16879]

lemma ns (r : ℕ) (h : qs.any fun q => q % 4 == 3 && padicValNat q r % 2 == 1) :
    ¬ ∃ x y, r = x ^ 2 + y ^ 2 := by
  have hp : ∀ q ∈ qs, q.Prime := by norm_num [qs]
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hr0 : r ≠ 0 := by rintro rfl; simp at h
  have := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat q r)
  intro hr
  obtain ⟨m, hm⟩ := Nat.eq_sq_add_sq_iff.1 hr q (Nat.mem_primeFactors.2 ⟨hp q hq, this, hr0⟩) h.1
  omega

lemma chk : ∀ c < 31, ∀ d < 2, 2 ^ c * 5 ^ d ≤ 1217712376 →
    qs.any (fun q => q % 4 == 3 && padicValNat q (4 * (1217712376 - 2 ^ c * 5 ^ d) + 1) % 2 == 1) := by
  decide +kernel

lemma tri (a b : ℕ) (h : a ≤ b) :
    4 * (triangular a + triangular b) + 1 = (a + b + 1) ^ 2 + (b - a) ^ 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have e (x : ℕ) : 2 * triangular x = x * (x + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self x).two_dvd
  have := e a
  have := e (a + t)
  rw [Nat.add_sub_cancel_left]
  nlinarith
end OMA.Sonnet_308597

open OMA.Sonnet_308597 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308597.main) := by
  intro h
  obtain ⟨a, b, c, d, hab, hd, hn⟩ := h 1217712376 (by norm_num)
  have hle : 2 ^ c * 5 ^ d ≤ 1217712376 := by omega
  have hc : c < 31 := by
    by_contra hc
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.1 hc)
    have := Nat.le_mul_of_pos_right (2 ^ c) (by positivity : 0 < 5 ^ d)
    omega
  exact ns _ (chk c hc d (by omega) hle) ⟨a + b + 1, b - a, by rw [← tri a b hab]; omega⟩
