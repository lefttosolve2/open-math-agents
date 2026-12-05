import OMAReductions.R_oeis_a126360_R1
import Mathlib

-- Credit: @eltociear
-- a(n+1) = 1ᵀ Aⁿ 1 for the 6×6 tridiagonal 0/1 matrix A. A direct check gives the vector identity
-- A³1 = 4A²1 - 3A1 - 1; applying Aⁿ yields v(n+3) = 4v(n+2) - 3v(n+1) - v(n) for v(n) = Aⁿ1, and summing
-- the entries gives a(m+4) = 4a(m+3) - 3a(m+2) - a(m+1).
-- The generating-function identity: coefficients 0..3 are checked from a = 1, 6, 16, 44, and every
-- coefficient k ≥ 4 is a(k) - 4a(k-1) + 3a(k-2) + a(k-3) = 0 by the recurrence.

namespace EltQ_oeis_a126360_R1_H2

open OMA.S_oeis_a126360 Matrix PowerSeries

noncomputable def v (n : ℕ) : Fin 6 → ℤ := adjacency ^ n *ᵥ ones

theorem base : adjacency ^ 3 *ᵥ ones =
    (4 : ℤ) • (adjacency ^ 2 *ᵥ ones) - (3 : ℤ) • (adjacency *ᵥ ones) - ones := by
  decide

theorem step (n : ℕ) : v (n + 3) = (4 : ℤ) • v (n + 2) - (3 : ℤ) • v (n + 1) - v n := by
  unfold v
  have e : ∀ k, adjacency ^ (n + k) *ᵥ ones = adjacency ^ n *ᵥ (adjacency ^ k *ᵥ ones) := by
    intro k; rw [pow_add, mulVec_mulVec]
  rw [e 3, base, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, ← e 2, mulVec_mulVec, ← pow_succ]

theorem a_succ (n : ℕ) : a (n + 1) = ∑ i, v n i := rfl

theorem rec' (m : ℕ) : a (m + 4) = 4 * a (m + 3) - 3 * a (m + 2) - a (m + 1) := by
  rw [a_succ, a_succ, a_succ, a_succ, step]
  simp [Finset.sum_sub_distrib, Finset.mul_sum]

theorem a0 : a 0 = 1 := rfl
theorem a1 : a 1 = 6 := by decide
theorem a2 : a 2 = 16 := by decide
theorem a3 : a 3 = 44 := by decide

theorem H2p : denominator * generating = numerator := by
  have e : denominator = C 1 * X ^ 3 + C 3 * X ^ 2 - C 4 * X ^ 1 + C 1 * X ^ 0 := by
    simp [denominator]
  have r : numerator = C (-1) * X ^ 3 - C 5 * X ^ 2 + C 2 * X ^ 1 + C 1 * X ^ 0 := by
    simp [numerator]
  rw [e, r, generating, mul_comm]
  ext k
  simp only [mul_sub, mul_add, ← mul_assoc, map_sub, map_add, coeff_mul_X_pow', coeff_mul_C, coeff_mk,
    coeff_C_mul_X_pow]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with h|h|h|h|h
  · subst h; simp only [coeff_C]; norm_num [a0, a1, a2, a3]
  · subst h; simp only [coeff_C]; norm_num [a0, a1, a2, a3]
  · subst h; simp only [coeff_C]; norm_num [a0, a1, a2, a3]
  · subst h; simp only [coeff_C]; norm_num [a0, a1, a2, a3]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    have hr := rec' m
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    simp only [coeff_C, e1, e2, e3, Nat.sub_zero, show 3 ≤ m + 4 from by omega,
      show 2 ≤ m + 4 from by omega, show 1 ≤ m + 4 from by omega, show 0 ≤ m + 4 from by omega, if_true,
      show m + 1 ≠ 0 from by omega, show m + 2 ≠ 0 from by omega, show m + 3 ≠ 0 from by omega,
      show m + 4 ≠ 0 from by omega, if_false]
    rw [hr]; ring

end EltQ_oeis_a126360_R1_H2

theorem OMA.solution : OMA.R_oeis_a126360_R1.H2 := EltQ_oeis_a126360_R1_H2.H2p
