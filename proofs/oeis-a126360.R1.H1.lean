import OMAReductions.R_oeis_a126360_R1
import Mathlib

-- Credit: @eltociear
-- a(n+1) = 1ᵀ Aⁿ 1 for the 6×6 tridiagonal 0/1 matrix A. A direct check gives the vector identity
-- A³1 = 4A²1 - 3A1 - 1; applying Aⁿ yields v(n+3) = 4v(n+2) - 3v(n+1) - v(n) for v(n) = Aⁿ1, and summing
-- the entries gives a(m+4) = 4a(m+3) - 3a(m+2) - a(m+1).

namespace EltQ_oeis_a126360_R1_H1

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

theorem H1p : ∀ n : ℕ, 3 < n → a n = 4 * a (n - 1) - 3 * a (n - 2) - a (n - 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simpa [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega] using rec' m

end EltQ_oeis_a126360_R1_H1

theorem OMA.solution : OMA.R_oeis_a126360_R1.H1 := EltQ_oeis_a126360_R1_H1.H1p
