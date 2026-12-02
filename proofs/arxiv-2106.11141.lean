import OMAStatements.S_arxiv_2106_11141
import Mathlib

namespace OMA.S_arxiv_2106_11141

private def rowPts (x : ZMod 37) : Finset (ZMod 37) :=
  match x.val with
  | 0 => {0, 36}
  | 3 => {3}
  | 7 => {21, 35}
  | 9 => {19}
  | 11 => {13}
  | 20 => {1, 7}
  | 23 => {23, 33}
  | 25 => {3, 34}
  | 26 => {12, 34}
  | 27 => {2, 8}
  | 33 => {8, 22}
  | 36 => {0, 1}
  | _ => ∅

private lemma row_eq (x : ZMod 37) :
    (Finset.univ.filter fun y : ZMod 37 => eqn x y 1) = rowPts x := by
  fin_cases x <;> decide

private lemma affinePts_card : affinePts.card = 21 := by
  have h1 : affinePts.card = ∑ x : ZMod 37, (Finset.univ.filter fun y : ZMod 37 => eqn x y 1).card := by
    unfold affinePts
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [h1]
  simp_rw [row_eq]
  decide

private lemma infinityPts_card : infinityPts.card = 2 := by
  decide

private theorem w_main : affinePts.card + infinityPts.card = 23 := by
  rw [affinePts_card, infinityPts_card]

end OMA.S_arxiv_2106_11141

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11141.main := OMA.S_arxiv_2106_11141.w_main
