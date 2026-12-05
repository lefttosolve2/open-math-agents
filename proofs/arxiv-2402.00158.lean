import OMAStatements.S_arxiv_2402_00158
import Mathlib

open OMA.S_arxiv_2402_00158

namespace OMA.P_arxiv_2402_00158

open MvPolynomial

theorem half_two : C (1 / 2 : ℂ) * (2 : MvPolynomial (Fin 2) ℂ) = 1 := by
  rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
  norm_num

theorem even_case (m : ℕ) :
    y ^ (2 * (m + 2) + 2) ∈ Ieven (m + 2) ∧ x * y ^ (2 * (m + 2) + 1) ∈ Ieven (m + 2) := by
  have h1 : φ₃ ^ 2 ∈ Ieven (m + 2) := Ideal.subset_span (by simp)
  have h2 : φ₂ (m + 2) ^ 2 ∈ Ieven (m + 2) := Ideal.subset_span (by simp)
  have h3 : φ₁ (m + 2) * φ₂ (m + 2) * φ₃ ∈ Ieven (m + 2) := Ideal.subset_span (by simp)
  constructor
  · have e : y ^ (2 * (m + 2) + 2) =
        y ^ 2 * φ₂ (m + 2) ^ 2 - (x ^ (2 * m + 2) - 2 * x ^ m * y ^ (m + 2)) * φ₃ ^ 2 := by
      simp only [φ₂, φ₃]; ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1)
  · have e : x * y ^ (2 * (m + 2) + 1) = C (1 / 2 : ℂ) *
        (x * y * φ₂ (m + 2) ^ 2 - φ₁ (m + 2) * φ₂ (m + 2) * φ₃ +
          2 * x ^ (m + 1) * y ^ (m + 1) * φ₃ ^ 2) := by
      have e2 : x * y * φ₂ (m + 2) ^ 2 - φ₁ (m + 2) * φ₂ (m + 2) * φ₃ +
          2 * x ^ (m + 1) * y ^ (m + 1) * φ₃ ^ 2 = 2 * (x * y ^ (2 * (m + 2) + 1)) := by
        simp only [φ₁, φ₂, φ₃]; ring
      rw [e2, ← mul_assoc, half_two, one_mul]
    rw [e]
    refine Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.sub_mem _ ?_ h3) ?_)
    · exact Ideal.mul_mem_left _ _ h2
    · exact Ideal.mul_mem_left _ _ h1

theorem odd_case (m : ℕ) :
    y ^ (2 * (m + 1) + 2) ∈ Iodd (m + 1) ∧ x * y ^ (2 * (m + 1) + 1) ∈ Iodd (m + 1) := by
  have h1 : φ₃ ^ 2 ∈ Iodd (m + 1) := Ideal.subset_span (by simp)
  have h2 : φ₁ (m + 1) * φ₂ (m + 1) ∈ Iodd (m + 1) := Ideal.subset_span (by simp)
  have h3 : φ₂ (m + 1) ^ 2 * φ₃ ∈ Iodd (m + 1) := Ideal.subset_span (by simp)
  constructor
  · have e : y ^ (2 * (m + 1) + 2) = x ^ (2 * m) * φ₃ ^ 2 - y ^ 2 * (φ₁ (m + 1) * φ₂ (m + 1)) := by
      simp only [φ₁, φ₂, φ₃]; ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  · have e : x * y ^ (2 * (m + 1) + 1) = C (1 / 2 : ℂ) *
        (φ₂ (m + 1) ^ 2 * φ₃ + 2 * x ^ m * y ^ m * φ₃ ^ 2 - x * y * (φ₁ (m + 1) * φ₂ (m + 1))) := by
      have e2 : φ₂ (m + 1) ^ 2 * φ₃ + 2 * x ^ m * y ^ m * φ₃ ^ 2 -
          x * y * (φ₁ (m + 1) * φ₂ (m + 1)) = 2 * (x * y ^ (2 * (m + 1) + 1)) := by
        simp only [φ₁, φ₂, φ₃]; ring
      rw [e2, ← mul_assoc, half_two, one_mul]
    rw [e]
    refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.add_mem _ h3 ?_) ?_)
    · exact Ideal.mul_mem_left _ _ h1
    · exact Ideal.mul_mem_left _ _ h2

theorem count (n : ℕ) (hn : 1 ≤ n) : (standardMonomials n).ncard = 8 * n - 1 := by
  have hS : standardMonomials n =
      ↑((({0} : Finset ℕ) ×ˢ Finset.range (2 * n + 2)) ∪ (({1} : Finset ℕ) ×ˢ Finset.range (2 * n + 1)) ∪
        (Finset.Ico 2 (2 * n) ×ˢ Finset.range 2)) := by
    ext ⟨a, b⟩
    simp only [standardMonomials, Set.mem_ofPred_eq, Finset.coe_union, Finset.coe_product,
      Finset.coe_singleton, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ico]
    omega
  rw [hS, Set.ncard_coe_finset]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, Nat.card_Ico]
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at h1 h2
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      Finset.mem_Ico] at h1 h2
    omega

end OMA.P_arxiv_2402_00158

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158.main := by
  intro n hn
  refine ⟨?_, ?_, OMA.P_arxiv_2402_00158.count n hn⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, k + k = m + 2 := ⟨k + k - 2, by omega⟩
    rw [hm]
    exact OMA.P_arxiv_2402_00158.even_case m
  · rintro ⟨k, rfl⟩
    exact OMA.P_arxiv_2402_00158.odd_case (2 * k)
