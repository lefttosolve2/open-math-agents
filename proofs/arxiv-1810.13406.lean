import OMAStatements.S_arxiv_1810_13406
import Mathlib

namespace OMA.S_arxiv_1810_13406

theorem cut_step {E V : Type} (edges : Finset E) (src dst : E → ℕ) (label : E → V) (n : ℕ)
    (h : ∀ e ∈ edges, src e < dst e ∧ dst e ≤ n + 1) (k : ℕ) (hk1 : 0 < k) (hkn : k ≤ n) :
    Ideal.Quotient.mk (vertexIdeal edges src dst label n)
        (edgeProduct label (edges.filter (fun e => src e < k ∧ k ≤ dst e))) =
      Ideal.Quotient.mk (vertexIdeal edges src dst label n)
        (edgeProduct label (edges.filter (fun e => src e < k + 1 ∧ k + 1 ≤ dst e))) := by
  classical
  set M := edges.filter (fun e => src e < k ∧ k < dst e) with hM
  have h1 : edges.filter (fun e => src e < k ∧ k ≤ dst e) = incoming edges dst k ∪ M := by
    ext e
    simp only [incoming, hM, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨he, h1, h2⟩
      rcases Nat.lt_or_ge k (dst e) with h3 | h3
      · exact Or.inr ⟨he, h1, h3⟩
      · exact Or.inl ⟨he, by omega⟩
    · rintro (⟨he, h1⟩ | ⟨he, h1, h2⟩)
      · have := h e he; exact ⟨he, by omega, by omega⟩
      · exact ⟨he, h1, by omega⟩
  have h2 : edges.filter (fun e => src e < k + 1 ∧ k + 1 ≤ dst e) = outgoing edges src k ∪ M := by
    ext e
    simp only [outgoing, hM, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨he, h1, h2⟩
      rcases Nat.lt_or_ge (src e) k with h3 | h3
      · exact Or.inr ⟨he, h3, by omega⟩
      · exact Or.inl ⟨he, by omega⟩
    · rintro (⟨he, h1⟩ | ⟨he, h1, h2⟩)
      · have := h e he; exact ⟨he, by omega, by omega⟩
      · exact ⟨he, by omega, by omega⟩
  have d1 : Disjoint (incoming edges dst k) M := by
    rw [Finset.disjoint_left]
    intro e he hm
    simp only [incoming, hM, Finset.mem_filter] at he hm
    omega
  have d2 : Disjoint (outgoing edges src k) M := by
    rw [Finset.disjoint_left]
    intro e he hm
    simp only [outgoing, hM, Finset.mem_filter] at he hm
    omega
  rw [h1, h2]
  unfold edgeProduct
  rw [Finset.prod_union d1, Finset.prod_union d2, map_mul, map_mul]
  congr 1
  rw [Ideal.Quotient.eq]
  apply Ideal.subset_span
  exact ⟨k, hk1, hkn, rfl⟩

end OMA.S_arxiv_1810_13406

open OMA.S_arxiv_1810_13406 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  intro E V edges src dst label n h
  classical
  have base : outgoing edges src 0 = edges.filter (fun e => src e < 1 ∧ 1 ≤ dst e) := by
    ext e
    simp only [outgoing, Finset.mem_filter]
    constructor
    · rintro ⟨he, h1⟩; have := h e he; exact ⟨he, by omega, by omega⟩
    · rintro ⟨he, h1, h2⟩; exact ⟨he, by omega⟩
  have top : incoming edges dst (n + 1) =
      edges.filter (fun e => src e < n + 1 ∧ n + 1 ≤ dst e) := by
    ext e
    simp only [incoming, Finset.mem_filter]
    constructor
    · rintro ⟨he, h1⟩; have := h e he; exact ⟨he, by omega, by omega⟩
    · rintro ⟨he, h1, h2⟩; have := h e he; exact ⟨he, by omega⟩
  have key : ∀ j, j ≤ n →
      Ideal.Quotient.mk (vertexIdeal edges src dst label n)
          (edgeProduct label (edges.filter (fun e => src e < 1 ∧ 1 ≤ dst e))) =
        Ideal.Quotient.mk (vertexIdeal edges src dst label n)
          (edgeProduct label (edges.filter (fun e => src e < j + 1 ∧ j + 1 ≤ dst e))) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [ih (by omega)]
      exact cut_step edges src dst label n h (j + 1) (by omega) hj
  rw [base, top]
  exact key n le_rfl
