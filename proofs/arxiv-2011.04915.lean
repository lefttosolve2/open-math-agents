import OMAStatements.S_arxiv_2011_04915
import Mathlib

namespace OMA.P_arxiv_2011_04915

open OMA.S_arxiv_2011_04915
open scoped BigOperators Polynomial

lemma partition_disjointUnion {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    {K : ℕ} (G : Decoration V E K) (H : Decoration W F K) :
    (G.disjointUnion H).partition = G.partition * H.partition := by
  classical
  unfold Decoration.partition
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow V W (Fin K)) (fun _ => by simp) ?_
  intro φ _
  simp only [Fintype.prod_sum_type, Decoration.disjointUnion, Equiv.sumArrowEquivProdArrow,
    Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  ring

end OMA.P_arxiv_2011_04915

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main := by
  intro V W E F _ _ _ _ K hK G H hG hH hG0 hH0 k
  have hGne : G.partition ≠ 0 := by
    rintro h
    rw [h] at hG0
    simp at hG0
  have hHne : H.partition ≠ 0 := by
    rintro h
    rw [h] at hH0
    simp at hH0
  unfold OMA.S_arxiv_2011_04915.inverseRootSum
  rw [OMA.P_arxiv_2011_04915.partition_disjointUnion, Polynomial.roots_mul (mul_ne_zero hGne hHne),
    Multiset.map_add, Multiset.sum_add]
