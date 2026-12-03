import OMAStatements.S_arxiv_2011_04915
import Mathlib

/-!
The partition polynomial of a disjoint union is the product of the two partition polynomials:
colourings of `V ⊕ W` split as pairs of colourings, and the vertex and edge products split
along the sums. Both factors are nonzero (nonzero constant term), so the roots of the product
are the sum of the root multisets, and the inverse power sum is additive.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main := by
  intro V W E F _ _ _ _ K _ G H _ _ hG hH k
  have hmul : (G.disjointUnion H).partition = G.partition * H.partition := by
    classical
    unfold OMA.S_arxiv_2011_04915.Decoration.partition
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type' (γ := Polynomial ℂ)]
    refine Eq.trans (Finset.sum_congr (by congr!) fun φ _ => rfl)
      (Fintype.sum_equiv (M := Polynomial ℂ) (Equiv.sumArrowEquivProdArrow V W (Fin K)) _ _
        fun φ => ?_)
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    exact mul_mul_mul_comm _ _ _ _
  have hp : G.partition ≠ 0 := fun h => hG (by rw [h, Polynomial.coeff_zero])
  have hq : H.partition ≠ 0 := fun h => hH (by rw [h, Polynomial.coeff_zero])
  unfold OMA.S_arxiv_2011_04915.inverseRootSum
  rw [hmul, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.sum_add]
