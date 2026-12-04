import OMAStatements.S_arxiv_2011_04915
import Mathlib

open OMA.S_arxiv_2011_04915
open scoped BigOperators Polynomial

lemma part_union {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] {K : ℕ}
    (G : Decoration V E K) (H : Decoration W F K) :
    (G.disjointUnion H).partition = G.partition * H.partition := by
  classical
  unfold Decoration.partition
  rw [Finset.sum_mul_sum]
  convert (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W (Fin K))
    (fun φ : V ⊕ W → Fin K => (∏ v, (G.disjointUnion H).vertex v (φ v)) *
        ∏ e, (G.disjointUnion H).edge e (φ ((G.disjointUnion H).ends e).1) (φ ((G.disjointUnion H).ends e).2))
    (fun p : (V → Fin K) × (W → Fin K) =>
      ((∏ v, G.vertex v (p.1 v)) * ∏ e, G.edge e (p.1 (G.ends e).1) (p.1 (G.ends e).2)) *
      ((∏ v, H.vertex v (p.2 v)) * ∏ e, H.edge e (p.2 (H.ends e).1) (p.2 (H.ends e).2)))
    (fun φ => ?_)).trans (Fintype.sum_prod_type _) using 1
  · congr; exact Subsingleton.elim _ _
  simp only [Fintype.prod_sum_type, Decoration.disjointUnion, Sum.elim_inl, Sum.elim_inr,
    Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd, Function.comp]
  ring

theorem X_main :
    ∀ {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
      {K : ℕ} (_ : 0 < K) (G : Decoration V E K) (H : Decoration W F K)
      (_ : G.IsSimple) (_ : H.IsSimple)
      (_ : G.partition.coeff 0 ≠ 0) (_ : H.partition.coeff 0 ≠ 0) (k : ℕ),
      inverseRootSum (G.disjointUnion H).partition k =
        inverseRootSum G.partition k + inverseRootSum H.partition k := by
  intro V W E F _ _ _ _ K _ G H _ _ hG hH k
  have hG0 : G.partition ≠ 0 := fun h => hG (by rw [h]; simp)
  have hH0 : H.partition ≠ 0 := fun h => hH (by rw [h]; simp)
  unfold inverseRootSum
  rw [part_union, Polynomial.roots_mul (mul_ne_zero hG0 hH0), Multiset.map_add, Multiset.sum_add]


theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main := X_main
