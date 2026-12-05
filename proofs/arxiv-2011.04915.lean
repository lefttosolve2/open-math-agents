import OMAStatements.S_arxiv_2011_04915
import Mathlib

open OMA.S_arxiv_2011_04915

theorem OMA.part_04915 {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    {K : ℕ} (G : Decoration V E K) (H : Decoration W F K) :
    (G.disjointUnion H).partition = G.partition * H.partition := by
  classical
  unfold Decoration.partition
  have e := Fintype.sum_equiv (M := Polynomial ℂ) (Equiv.sumArrowEquivProdArrow V W (Fin K))
    (fun φ => (∏ v, (G.disjointUnion H).vertex v (φ v)) *
      ∏ e, (G.disjointUnion H).edge e (φ ((G.disjointUnion H).ends e).1)
        (φ ((G.disjointUnion H).ends e).2))
    (fun p => ((∏ v, G.vertex v (p.1 v)) * ∏ e, G.edge e (p.1 (G.ends e).1) (p.1 (G.ends e).2)) *
        ((∏ w, H.vertex w (p.2 w)) * ∏ f, H.edge f (p.2 (H.ends f).1) (p.2 (H.ends f).2)))
    (fun φ => by
      simp [Fintype.prod_sum_type, Decoration.disjointUnion, Equiv.sumArrowEquivProdArrow]
      ring)
  simp only [Fintype.sum_prod_type] at e
  rw [Finset.sum_mul_sum]
  convert e using 3

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main := by
  intro V W E F _ _ _ _ K hK G H hG hH hG0 hH0 k
  have hp : G.partition ≠ 0 := fun h => hG0 (by rw [h]; simp)
  have hq : H.partition ≠ 0 := fun h => hH0 (by rw [h]; simp)
  unfold inverseRootSum
  rw [OMA.part_04915, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.sum_add]
