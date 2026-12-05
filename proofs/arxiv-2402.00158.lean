import OMAStatements.S_arxiv_2402_00158
import Mathlib

/-!
The four memberships are explicit polynomial combinations of the three generators, the ones
displayed in the paper (with the corrected sign in the odd case), checked by ring arithmetic and
the fact that the constant 1 / 2 times 2 is 1. The standard monomials are the pairs with
b at most 1 and a less than 2 n, the pairs (0, b) with b from 2 to 2 n + 1, and the pairs (1, b)
with b from 2 to 2 n, which gives 4 n + 2 n + (2 n - 1) monomials.
-/

private lemma mem_span3_aux {R : Type} [CommRing R] (a b c ca cb cc : R) :
    ca * a + cb * b + cc * c ∈ Ideal.span ({a, b, c} : Set R) := by
  refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ?_))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ?_))) (Ideal.mul_mem_left _ _ (Ideal.subset_span ?_))
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

open MvPolynomial OMA.S_arxiv_2402_00158 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158.main := by
  intro n hn
  have hC : (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro heven
    obtain ⟨k, hk⟩ := heven
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    constructor
    · have h := mem_span3_aux (φ₃ ^ 2) (φ₂ (m + 2) ^ 2) (φ₁ (m + 2) * φ₂ (m + 2) * φ₃)
        (-(x ^ (2 * m + 2) - 2 * x ^ m * y ^ (m + 2))) (y ^ 2) 0
      have e : y ^ (2 * (m + 2) + 2)
          = -(x ^ (2 * m + 2) - 2 * x ^ m * y ^ (m + 2)) * φ₃ ^ 2 + y ^ 2 * φ₂ (m + 2) ^ 2
            + 0 * (φ₁ (m + 2) * φ₂ (m + 2) * φ₃) := by
        unfold φ₁ φ₂ φ₃
        ring
      rw [e]
      exact h
    · have h := mem_span3_aux (φ₃ ^ 2) (φ₂ (m + 2) ^ 2) (φ₁ (m + 2) * φ₂ (m + 2) * φ₃)
        (x ^ (m + 1) * y ^ (m + 1)) (C (1 / 2 : ℂ) * (x * y)) (-C (1 / 2 : ℂ))
      have e : x * y ^ (2 * (m + 2) + 1)
          = x ^ (m + 1) * y ^ (m + 1) * φ₃ ^ 2 + C (1 / 2 : ℂ) * (x * y) * φ₂ (m + 2) ^ 2
            + -C (1 / 2 : ℂ) * (φ₁ (m + 2) * φ₂ (m + 2) * φ₃) := by
        unfold φ₁ φ₂ φ₃
        linear_combination (-(x * y ^ (2 * m + 5) - x ^ (m + 3) * y ^ (m + 3))) * hC
      rw [e]
      exact h
  · intro _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    constructor
    · have h := mem_span3_aux (φ₃ ^ 2) (φ₁ (m + 1) * φ₂ (m + 1)) (φ₂ (m + 1) ^ 2 * φ₃)
        (x ^ (2 * m)) (-y ^ 2) 0
      have e : y ^ (2 * (m + 1) + 2)
          = x ^ (2 * m) * φ₃ ^ 2 + -y ^ 2 * (φ₁ (m + 1) * φ₂ (m + 1))
            + 0 * (φ₂ (m + 1) ^ 2 * φ₃) := by
        unfold φ₁ φ₂ φ₃
        ring
      rw [e]
      exact h
    · have h := mem_span3_aux (φ₃ ^ 2) (φ₁ (m + 1) * φ₂ (m + 1)) (φ₂ (m + 1) ^ 2 * φ₃)
        (x ^ m * y ^ m) (-(C (1 / 2 : ℂ) * (x * y))) (C (1 / 2 : ℂ))
      have e : x * y ^ (2 * (m + 1) + 1)
          = x ^ m * y ^ m * φ₃ ^ 2 + -(C (1 / 2 : ℂ) * (x * y)) * (φ₁ (m + 1) * φ₂ (m + 1))
            + C (1 / 2 : ℂ) * (φ₂ (m + 1) ^ 2 * φ₃) := by
        unfold φ₁ φ₂ φ₃
        linear_combination (-(x * y ^ (2 * m + 3) - x ^ (m + 2) * y ^ (m + 2))) * hC
      rw [e]
      exact h
  · have hset : standardMonomials n = ↑((Finset.range (2 * n) ×ˢ Finset.range 2)
        ∪ (({0} : Finset ℕ) ×ˢ Finset.Icc 2 (2 * n + 1))
        ∪ (({1} : Finset ℕ) ×ˢ Finset.Icc 2 (2 * n))) := by
      ext ⟨a, b⟩
      simp [standardMonomials]
      omega
    have hd1 : Disjoint (Finset.range (2 * n) ×ˢ Finset.range 2)
        (({0} : Finset ℕ) ×ˢ Finset.Icc 2 (2 * n + 1)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp at h1 h2
      omega
    have hd2 : Disjoint ((Finset.range (2 * n) ×ˢ Finset.range 2)
        ∪ (({0} : Finset ℕ) ×ˢ Finset.Icc 2 (2 * n + 1)))
        (({1} : Finset ℕ) ×ˢ Finset.Icc 2 (2 * n)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp at h1 h2
      omega
    rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_singleton,
      Finset.card_singleton, Nat.card_Icc, Nat.card_Icc]
    omega
