import OMAStatements.S_arxiv_2402_00158
import Mathlib

open MvPolynomial in
open OMA.S_arxiv_2402_00158 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158.main := by
  intro n hn
  have h2 : C (2⁻¹ : ℂ) * (2 : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro he
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
      obtain ⟨k, hk⟩ := he; exact ⟨n - 2, by omega⟩
    have g1 : φ₃ ^ 2 ∈ Ieven (m + 2) := Ideal.subset_span (by simp)
    have g2 : φ₂ (m + 2) ^ 2 ∈ Ieven (m + 2) := Ideal.subset_span (by simp)
    have g3 : φ₁ (m + 2) * φ₂ (m + 2) * φ₃ ∈ Ieven (m + 2) := Ideal.subset_span (by simp)
    constructor
    · have e : y ^ (2 * (m + 2) + 2) =
          y ^ 2 * φ₂ (m + 2) ^ 2 - (x ^ (2 * m + 2) - 2 * x ^ m * y ^ (m + 2)) * φ₃ ^ 2 := by
        simp only [φ₂, φ₃]; ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ g2) (Ideal.mul_mem_left _ _ g1)
    · have e : x * y ^ (2 * (m + 2) + 1) =
          C (2⁻¹ : ℂ) * ((x * y) * φ₂ (m + 2) ^ 2 - φ₁ (m + 2) * φ₂ (m + 2) * φ₃
            + (2 * x ^ (m + 1) * y ^ (m + 1)) * φ₃ ^ 2) := by
        simp only [φ₁, φ₂, φ₃]
        linear_combination (-(x * y ^ (2 * (m + 2) + 1))) * h2
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ g2) g3)
        (Ideal.mul_mem_left _ _ g1))
  · intro ho
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have g1 : φ₃ ^ 2 ∈ Iodd (m + 1) := Ideal.subset_span (by simp)
    have g2 : φ₁ (m + 1) * φ₂ (m + 1) ∈ Iodd (m + 1) := Ideal.subset_span (by simp)
    have g3 : φ₂ (m + 1) ^ 2 * φ₃ ∈ Iodd (m + 1) := Ideal.subset_span (by simp)
    constructor
    · have e : y ^ (2 * (m + 1) + 2) = x ^ (2 * m) * φ₃ ^ 2 - y ^ 2 * (φ₁ (m + 1) * φ₂ (m + 1)) := by
        simp only [φ₁, φ₂, φ₃]; ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ g1) (Ideal.mul_mem_left _ _ g2)
    · have e : x * y ^ (2 * (m + 1) + 1) =
          C (2⁻¹ : ℂ) * (φ₂ (m + 1) ^ 2 * φ₃ + (2 * x ^ m * y ^ m) * φ₃ ^ 2
            - (x * y) * (φ₁ (m + 1) * φ₂ (m + 1))) := by
        simp only [φ₁, φ₂, φ₃]
        linear_combination (-(x * y ^ (2 * (m + 1) + 1))) * h2
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.add_mem _ g3 (Ideal.mul_mem_left _ _ g1))
        (Ideal.mul_mem_left _ _ g2))
  · have hS : standardMonomials n =
        ((({0} ×ˢ Finset.range (2 * n + 2)) ∪ ({1} ×ˢ Finset.range (2 * n + 1)) ∪
          (Finset.Ico 2 (2 * n) ×ˢ Finset.range 2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      ext ⟨a, b⟩
      simp only [standardMonomials, Set.mem_setOf_eq, Finset.coe_union, Finset.coe_product,
        Set.mem_union, Set.mem_prod, Finset.coe_singleton, Set.mem_singleton_iff,
        Finset.coe_range, Set.mem_Iio, Finset.coe_Ico, Set.mem_Ico]
      constructor <;> intro h <;> omega
    rw [hS, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, Nat.card_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_product, Finset.mem_singleton] at hp hq
      omega
    · rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
        Finset.mem_Ico] at hp hq
      omega
