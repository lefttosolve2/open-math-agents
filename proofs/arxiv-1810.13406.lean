import OMAStatements.S_arxiv_1810_13406
import Mathlib

open OMA.S_arxiv_1810_13406

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  classical
  intro E V edges src dst label n h
  -- (A) the cut at level 0 is the set of edges leaving vertex 0
  have hA : edges.filter (fun e => src e ≤ 0 ∧ 0 < dst e) = outgoing edges src 0 := by
    unfold outgoing
    apply Finset.filter_congr
    intro e he
    have := (h e he).1
    omega
  -- (B) the cut at level n is the set of edges entering vertex n + 1
  have hB : edges.filter (fun e => src e ≤ n ∧ n < dst e) = incoming edges dst (n + 1) := by
    unfold incoming
    apply Finset.filter_congr
    intro e he
    have := h e he
    omega
  -- (C) cut v = Q v ∪ incoming (v + 1)
  have hC : ∀ v, edges.filter (fun e => src e ≤ v ∧ v < dst e) =
      edges.filter (fun e => src e ≤ v ∧ v + 1 < dst e) ∪ incoming edges dst (v + 1) := by
    intro v
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, incoming]
    constructor
    · rintro ⟨he, h1, h2⟩
      by_cases h3 : dst e = v + 1
      · exact Or.inr ⟨he, h3⟩
      · exact Or.inl ⟨he, h1, by omega⟩
    · rintro (⟨he, h1, h2⟩ | ⟨he, h3⟩)
      · exact ⟨he, h1, by omega⟩
      · have := (h e he).1
        exact ⟨he, by omega, by omega⟩
  -- (D) cut (v + 1) = Q v ∪ outgoing (v + 1)
  have hD : ∀ v, edges.filter (fun e => src e ≤ v + 1 ∧ v + 1 < dst e) =
      edges.filter (fun e => src e ≤ v ∧ v + 1 < dst e) ∪ outgoing edges src (v + 1) := by
    intro v
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, outgoing]
    constructor
    · rintro ⟨he, h1, h2⟩
      by_cases h3 : src e = v + 1
      · exact Or.inr ⟨he, h3⟩
      · exact Or.inl ⟨he, by omega, h2⟩
    · rintro (⟨he, h1, h2⟩ | ⟨he, h3⟩)
      · exact ⟨he, by omega, h2⟩
      · have := (h e he).1
        exact ⟨he, by omega, by omega⟩
  have hCd : ∀ v, Disjoint (edges.filter (fun e => src e ≤ v ∧ v + 1 < dst e))
      (incoming edges dst (v + 1)) := by
    intro v
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, incoming] at h1 h2
    omega
  have hDd : ∀ v, Disjoint (edges.filter (fun e => src e ≤ v ∧ v + 1 < dst e))
      (outgoing edges src (v + 1)) := by
    intro v
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, outgoing] at h1 h2
    omega
  -- (E) products over disjoint unions
  have hE : ∀ s t : Finset E, Disjoint s t →
      edgeProduct label (s ∪ t) = edgeProduct label s * edgeProduct label t := by
    intro s t hst
    unfold edgeProduct
    exact Finset.prod_union hst
  -- (F) the vertex relations in the quotient
  have hF : ∀ v, 0 < v → v ≤ n →
      Ideal.Quotient.mk (vertexIdeal edges src dst label n)
          (edgeProduct label (incoming edges dst v)) =
        Ideal.Quotient.mk (vertexIdeal edges src dst label n)
          (edgeProduct label (outgoing edges src v)) := by
    intro v hv0 hvn
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨v, hv0, hvn, rfl⟩)
  -- (G) all cuts have the same class
  have hG : ∀ v, v ≤ n →
      Ideal.Quotient.mk (vertexIdeal edges src dst label n)
          (edgeProduct label (edges.filter (fun e => src e ≤ v ∧ v < dst e))) =
        Ideal.Quotient.mk (vertexIdeal edges src dst label n)
          (edgeProduct label (edges.filter (fun e => src e ≤ 0 ∧ 0 < dst e))) := by
    intro v
    induction v with
    | zero => intro _; rfl
    | succ v ih =>
      intro hv
      rw [← ih (by omega), hD v, hC v, hE _ _ (hDd v), hE _ _ (hCd v), map_mul, map_mul,
        hF (v + 1) (by omega) hv]
  rw [← hA, ← hB]
  exact (hG n le_rfl).symm
