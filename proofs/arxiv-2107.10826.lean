import OMAStatements.S_arxiv_2107_10826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_10826.main := by
  intro V G _ _ Q hQ F f A B hAB hA hB hBA hout
  unfold OMA.S_arxiv_2107_10826.frozenCoeff OMA.S_arxiv_2107_10826.mutate
  constructor
  · rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    simp [zpow_neg]
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hjA : j ≠ A := fun h => hA (h ▸ hj)
    have hBA' : B ≠ A := fun h => hAB h.symm
    have h1 : max (Q A j) 0 = Q A j := max_eq_left (hout j hj)
    have h2 : max (-Q B A) 0 = 0 := by rw [hBA]; decide
    have h3 : max (Q B A) 0 = 1 := by rw [hBA]; decide
    rw [if_neg (by tauto), h1, h2, h3, ← zpow_add]
    congr 1
    ring
