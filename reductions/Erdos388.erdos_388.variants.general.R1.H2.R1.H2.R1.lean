import OMAReductions.R_Erdos388_erdos_388_variants_general_R1_H2_R1

/-!
# Erdős 388 H2: bound block length, then finite fibres

Split the open finiteness statement into:

* `H1` — for fixed `a, b`, only finitely many solutions can appear for each fixed
  length pair `(k₁, k₂)`
* `H2` — for fixed `a, b`, the lower-block length `k₁` is bounded

A finite union of finite sets is finite, so these close the parent `H2`.
-/

-- Credit: @josephabickel

namespace OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1_H2_R1

open Finset

/-- For fixed lengths, only finitely many basepoints remain. -/
def H1 : Prop :=
  ∀ a b k₁ k₂ : ℕ, 0 < a → 0 < b → 2 < k₁ → 2 < k₂ → k₂ ≤ k₁ →
    {(m₁, m₂) : ℕ × ℕ |
      m₁ + k₁ ≤ m₂ ∧ a ≤ m₂ ∧ k₂ < m₂ ∧
      (∀ p ∈ (∏ j ∈ Icc 1 k₂, (m₂ + j)).primeFactors, p ≤ m₂) ∧
      a * (∏ i ∈ Icc 1 k₁, (m₁ + i)) = b * (∏ j ∈ Icc 1 k₂, (m₂ + j))}.Finite

/-- For fixed coefficients, the lower block length is bounded. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    ∃ K : ℕ, ∀ m₁ k₁ m₂ k₂ : ℕ,
      2 < k₁ → 2 < k₂ → k₂ ≤ k₁ → m₁ + k₁ ≤ m₂ → a ≤ m₂ → k₂ < m₂ →
      (∀ p ∈ (∏ j ∈ Icc 1 k₂, (m₂ + j)).primeFactors, p ≤ m₂) →
      a * (∏ i ∈ Icc 1 k₁, (m₁ + i)) = b * (∏ j ∈ Icc 1 k₂, (m₂ + j)) →
      k₁ ≤ K

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1.H2 := by
  intro hFib hBound a b ha hb
  obtain ⟨K, hK⟩ := hBound a b ha hb
  let S := {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ |
    2 < k₁ ∧ 2 < k₂ ∧ k₂ ≤ k₁ ∧ m₁ + k₁ ≤ m₂ ∧ a ≤ m₂ ∧ k₂ < m₂ ∧
    (∀ p ∈ (∏ j ∈ Icc 1 k₂, (m₂ + j)).primeFactors, p ≤ m₂) ∧
    a * (∏ i ∈ Icc 1 k₁, (m₁ + i)) = b * (∏ j ∈ Icc 1 k₂, (m₂ + j))}
  have hSub : S ⊆ ⋃ k₁ ∈ Icc 3 K, ⋃ k₂ ∈ Icc 3 k₁,
      (fun p : ℕ × ℕ => (p.1, k₁, p.2, k₂)) ''
        {(m₁, m₂) : ℕ × ℕ |
          m₁ + k₁ ≤ m₂ ∧ a ≤ m₂ ∧ k₂ < m₂ ∧
          (∀ p ∈ (∏ j ∈ Icc 1 k₂, (m₂ + j)).primeFactors, p ≤ m₂) ∧
          a * (∏ i ∈ Icc 1 k₁, (m₁ + i)) = b * (∏ j ∈ Icc 1 k₂, (m₂ + j))} := by
    intro ⟨m₁, k₁, m₂, k₂⟩ ⟨hk1, hk2, hkk, hm, ham, hkm, hp, he⟩
    have hk1K : k₁ ≤ K := hK m₁ k₁ m₂ k₂ hk1 hk2 hkk hm ham hkm hp he
    have hk1' : 3 ≤ k₁ := Nat.succ_le_of_lt hk1
    refine Set.mem_iUnion.2 ⟨k₁, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_Icc.2 ⟨hk1', hk1K⟩
    · refine Set.mem_iUnion.2 ⟨k₂, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
      · exact Finset.mem_Icc.2 ⟨Nat.succ_le_of_lt hk2, hkk⟩
      · exact ⟨(m₁, m₂), ⟨hm, ham, hkm, hp, he⟩, rfl⟩
  refine (Set.Finite.subset ?_ hSub)
  refine Finset.finite_toSet _ |>.biUnion fun k₁ hk₁ =>
    Finset.finite_toSet _ |>.biUnion fun k₂ hk₂ =>
      (hFib a b k₁ k₂ ha hb (by
        have := (Finset.mem_Icc.1 hk₁).1
        omega) (by
        have := (Finset.mem_Icc.1 hk₂).1
        omega) (by
        have := (Finset.mem_Icc.1 hk₂).2
        exact this)).image _

end OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1_H2_R1
