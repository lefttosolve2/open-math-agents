import OMAReductions.R_oeis_a126360_R1

namespace OMA.K1_oeis_a126360_H1
open OMA.S_oeis_a126360 Matrix

theorem mv (v : Fin 6 → ℤ) : adjacency *ᵥ v = ![v 0 + v 1, v 0 + v 1 + v 2, v 1 + v 2 + v 3,
    v 2 + v 3 + v 4, v 3 + v 4 + v 5, v 4 + v 5] := by
  ext i
  fin_cases i <;> simp [adjacency, mulVec, dotProduct, Fin.sum_univ_six] <;> ring

theorem base : adjacency ^ 3 *ᵥ ones =
    4 • (adjacency ^ 2 *ᵥ ones) - 3 • (adjacency ^ 1 *ᵥ ones) - adjacency ^ 0 *ᵥ ones := by
  simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, one_mulVec, mv]
  ext i
  fin_cases i <;> simp [ones] <;> norm_num

theorem step (m : ℕ) : adjacency ^ (m + 3) *ᵥ ones =
    4 • (adjacency ^ (m + 2) *ᵥ ones) - 3 • (adjacency ^ (m + 1) *ᵥ ones) - adjacency ^ m *ᵥ ones := by
  have e : ∀ k, adjacency ^ (m + k) *ᵥ ones = adjacency ^ m *ᵥ (adjacency ^ k *ᵥ ones) := by
    intro k; rw [pow_add, ← mulVec_mulVec]
  rw [e 3, e 2, e 1, show adjacency ^ m *ᵥ ones = adjacency ^ m *ᵥ (adjacency ^ 0 *ᵥ ones) by simp, base,
    mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul]

end OMA.K1_oeis_a126360_H1

open OMA.S_oeis_a126360 Matrix in
theorem OMA.solution : OMA.R_oeis_a126360_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = (m + 2) + 1 by omega, show m + 4 - 2 = (m + 1) + 1 by omega,
    show m + 4 - 3 = m + 1 by omega]
  show ∑ i, (adjacency ^ (m + 3) *ᵥ ones) i = 4 * ∑ i, (adjacency ^ (m + 2) *ᵥ ones) i -
    3 * ∑ i, (adjacency ^ (m + 1) *ᵥ ones) i - ∑ i, (adjacency ^ m *ᵥ ones) i
  rw [OMA.K1_oeis_a126360_H1.step m]
  simp [Finset.sum_sub_distrib, Finset.mul_sum]
