import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1_H1_R1

open Filter

/-- An inverse cubic logarithmic saving for progression-free intervals. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ L : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range L →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ t < k, a + t * d ∈ A) →
      (Nat.log 2 L) ^ 3 * A.card ≤ L

/-- Dyadic scales can absorb the density factor and any fixed interval cutoff. -/
def H2 : Prop :=
  ∀ B : ℕ, ∀ᶠ j : ℕ in atTop, ∃ N : ℕ, 0 < N ∧ B ≤ 4 * N ∧
    (N : ℝ) ≤ Real.exp ((2 : ℝ) ^ j) ∧
    4 * 2 ^ (2 * j) ≤ (Nat.log 2 (4 * N)) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1.H1 := by
  intro hInterval hScale k hk
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hInterval k hk)
  refine ⟨1, by decide, (hScale B).mono ?_⟩
  intro j hj
  obtain ⟨N, hN, hL, he, hlog⟩ := hj
  refine ⟨N, hN, by simpa using he, ?_⟩
  intro A hA hdense
  have hprog : ∃ a d : ℕ, 0 < d ∧ ∀ t < k, a + t * d ∈ A := by
    by_contra h
    have hu := (Nat.mul_le_mul_right A.card hlog).trans (hB _ hL A hA h)
    rw [Nat.mul_assoc] at hu
    exact (Nat.not_lt_of_ge hu) hdense
  obtain ⟨a, d, hd, ht⟩ := hprog
  have hbound (t : ℕ) (htk : t < k) := Finset.mem_range.mp (hA (ht t htk))
  have hfirst := hbound 1 (by omega)
  simp at hfirst
  refine ⟨a, d, hd, by omega, ?_⟩
  intro t htk
  rw [Nat.mod_eq_of_lt (hbound t htk)]
  exact ht t htk

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1_H1_R1
