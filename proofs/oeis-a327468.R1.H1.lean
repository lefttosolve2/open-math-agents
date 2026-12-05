import OMAReductions.R_oeis_a327468_R1

-- Every power 3^j with j at least 1 divides 2^(3^j) + 1, by the cube identity
-- (x + 1)^3 = x^3 + 1 + 3 x (x + 1); so the set is unbounded.

namespace OMAHelp_a327468
theorem step (j : ℕ) (hj : 1 ≤ j) (h : 3 ^ j ∣ 2 ^ (3 ^ j) + 1) :
    3 ^ (j + 1) ∣ 2 ^ (3 ^ (j + 1)) + 1 := by
  set x := 2 ^ (3 ^ j) with hx
  have e : 2 ^ (3 ^ (j + 1)) = x ^ 3 := by rw [hx, ← pow_mul, pow_succ]
  rw [e]
  have key : x ^ 3 + 1 + 3 * x * (x + 1) = (x + 1) ^ 3 := by ring
  have h1 : 3 ^ (j + 1) ∣ (x + 1) ^ 3 := by
    have : 3 ^ (3 * j) ∣ (x + 1) ^ 3 := by rw [pow_mul']; exact pow_dvd_pow_of_dvd h 3
    exact (Nat.pow_dvd_pow 3 (by omega)).trans this
  have h2 : 3 ^ (j + 1) ∣ 3 * x * (x + 1) := by
    rw [pow_succ, mul_comm (3 ^ j) 3, mul_assoc]
    exact Nat.mul_dvd_mul_left 3 (Dvd.dvd.mul_left h x)
  rw [← key] at h1
  exact (Nat.dvd_add_left h2).mp h1

theorem all (j : ℕ) : 3 ^ (j + 1) ∣ 2 ^ (3 ^ (j + 1)) + 1 := by
  induction j with
  | zero => decide
  | succ j ih => exact step (j + 1) (by omega) ih
end OMAHelp_a327468

open OMAHelp_a327468 in
theorem OMA.solution : OMA.R_oeis_a327468_R1.H1 := by
  show Set.Infinite {m : ℕ | 0 < m ∧ m ∣ 2 ^ m + 2 - 1}
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have hmem : 3 ^ (N + 1) ∈ {m : ℕ | 0 < m ∧ m ∣ 2 ^ m + 2 - 1} := by
    refine ⟨by positivity, ?_⟩
    have := all N
    rwa [Nat.add_sub_assoc (by norm_num : 1 ≤ 2)]
  have h1 := hN hmem
  have h2 : N < 3 ^ (N + 1) := (Nat.lt_pow_self (by norm_num)).trans
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))
  omega
