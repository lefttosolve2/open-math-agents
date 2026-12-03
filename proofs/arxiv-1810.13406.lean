import OMAStatements.S_arxiv_1810_13406
import Mathlib

namespace CutProof
open OMA.S_arxiv_1810_13406
open scoped BigOperators

lemma product_union {E V : Type} [DecidableEq E] (label : E → V)
    (a b : Finset E) (h : Disjoint a b) :
    edgeProduct label (a ∪ b) = edgeProduct label a * edgeProduct label b := by
  exact Finset.prod_union h

end CutProof

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  classical
  intro E V edges src dst label n h
  let I := OMA.S_arxiv_1810_13406.vertexIdeal edges src dst label n
  let q := Ideal.Quotient.mk I
  let C := fun k => edges.filter (fun e => src e ≤ k ∧ k < dst e)
  have step : ∀ k, k < n →
      q (OMA.S_arxiv_1810_13406.edgeProduct label (C k)) =
      q (OMA.S_arxiv_1810_13406.edgeProduct label (C (k+1))) := by
    intro k hk
    let A := edges.filter (fun e => src e ≤ k ∧ k+1 < dst e)
    let B := OMA.S_arxiv_1810_13406.incoming edges dst (k+1)
    let D := OMA.S_arxiv_1810_13406.outgoing edges src (k+1)
    have old : C k = A ∪ B := by
      ext e
      simp only [C, A, B, OMA.S_arxiv_1810_13406.incoming,
        Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he, hs, hd⟩
        by_cases hh : dst e = k+1
        · exact Or.inr ⟨he, hh⟩
        · exact Or.inl ⟨he, hs, by omega⟩
      · rintro (⟨he, hs, hd⟩ | ⟨he, hd⟩)
        · exact ⟨he, hs, by omega⟩
        · have := h e he; exact ⟨he, by omega, by omega⟩
    have new : C (k+1) = A ∪ D := by
      ext e
      simp only [C, A, D, OMA.S_arxiv_1810_13406.outgoing,
        Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he, hs, hd⟩
        by_cases hh : src e = k+1
        · exact Or.inr ⟨he, hh⟩
        · exact Or.inl ⟨he, by omega, hd⟩
      · rintro (⟨he, hs, hd⟩ | ⟨he, hs⟩)
        · exact ⟨he, by omega, hd⟩
        · have := h e he; exact ⟨he, by omega, by omega⟩
    have ab : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro e ha hb
      simp only [A, B, OMA.S_arxiv_1810_13406.incoming, Finset.mem_filter] at ha hb
      omega
    have ad : Disjoint A D := by
      apply Finset.disjoint_left.mpr
      intro e ha hd
      simp only [A, D, OMA.S_arxiv_1810_13406.outgoing, Finset.mem_filter] at ha hd
      omega
    have local_eq : q (OMA.S_arxiv_1810_13406.edgeProduct label B) =
        q (OMA.S_arxiv_1810_13406.edgeProduct label D) := by
      apply Ideal.Quotient.eq.mpr
      apply Ideal.subset_span
      exact ⟨k+1, by omega, by omega, rfl⟩
    rw [old, new, CutProof.product_union label A B ab,
      CutProof.product_union label A D ad, map_mul, map_mul, local_eq]
  have chain : ∀ k, k ≤ n →
      q (OMA.S_arxiv_1810_13406.edgeProduct label (C 0)) =
      q (OMA.S_arxiv_1810_13406.edgeProduct label (C k)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (step k (by omega))
  have first : C 0 = OMA.S_arxiv_1810_13406.outgoing edges src 0 := by
    ext e
    simp only [C, OMA.S_arxiv_1810_13406.outgoing, Finset.mem_filter]
    constructor
    · rintro ⟨he, hs, hd⟩; exact ⟨he, by omega⟩
    · rintro ⟨he, hs⟩; have := h e he; exact ⟨he, by omega, by omega⟩
  have last : C n = OMA.S_arxiv_1810_13406.incoming edges dst (n+1) := by
    ext e
    simp only [C, OMA.S_arxiv_1810_13406.incoming, Finset.mem_filter]
    constructor
    · rintro ⟨he, hs, hd⟩; have := h e he; exact ⟨he, by omega⟩
    · rintro ⟨he, hd⟩; have := h e he; exact ⟨he, by omega, by omega⟩
  simpa only [first, last] using chain n le_rfl
