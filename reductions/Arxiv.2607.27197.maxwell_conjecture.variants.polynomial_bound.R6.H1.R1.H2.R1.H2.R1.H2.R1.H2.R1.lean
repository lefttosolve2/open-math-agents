import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Reduce the neutral meridional count to nonneutral arrays by preserving a
finite sample under a small change to one strength.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Bound positive-height meridional equilibria when the total is nonzero. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (t c : Fin (2 * m) → ℝ), Function.Injective t →
    (∃ k, c k ≠ 0) → (∑ k, c k) ≠ 0 →
    ({v : ℝ × ℝ | 0 < v.2 ∧
      (∑ k, c k * (t k - v.1) / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0 ∧
      (∑ k, c k / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0}).encard < (m : ℕ∞)

/-- Every finite neutral sample is preserved in cardinality by an arbitrarily
small nonzero change to a single source strength. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (t c : Fin (2 * m) → ℝ), Function.Injective t →
    (∃ k, c k ≠ 0) → (∑ k, c k) = 0 →
    ∀ T : Finset (ℝ × ℝ),
      (∀ v ∈ T, 0 < v.2 ∧
        (∑ k, c k * (t k - v.1) / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0 ∧
        (∑ k, c k / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0) →
      ∀ δ : ℝ, 0 < δ → ∃ (j : Fin (2 * m)) (ε : ℝ), ε ≠ 0 ∧ |ε| < δ ∧
        let c' (k : Fin (2 * m)) := c k + if k = j then ε else 0
        (T.card : ℕ∞) ≤
          ({v : ℝ × ℝ | 0 < v.2 ∧
            (∑ k, c' k * (t k - v.1) / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0 ∧
            (∑ k, c' k / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0}).encard

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hNonneutral hPersist m hm t c ht hc htotal
  by_contra! hlarge
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_encard_eq hlarge
  let hfinite := Set.finite_of_encard_eq_coe hcard
  let T := hfinite.toFinset
  have hTcard : (T.card : ℕ∞) = m :=
    hfinite.encard_eq_coe_toFinset_card.symm.trans hcard
  obtain ⟨j, ε, hε, _, hbound⟩ := hPersist m hm t c ht hc htotal T
    (fun v hv => hS (hfinite.mem_toFinset.mp hv)) 1 zero_lt_one
  let c' (k : Fin (2 * m)) := c k + if k = j then ε else 0
  have hsum : (∑ k, c' k) = ε := by
    simp [c', Finset.sum_add_distrib, htotal]
  have hnonzero : ∃ k, c' k ≠ 0 := by
    by_contra! hz
    simp [hz, hε.symm] at hsum
  have hcount := hNonneutral m hm t c' ht hnonzero (hsum ▸ hε)
  exact (not_lt_of_ge (hTcard.symm.trans_le hbound)) hcount

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
