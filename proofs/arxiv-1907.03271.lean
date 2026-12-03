import OMAStatements.S_arxiv_1907_03271
import Mathlib

open OMA.S_arxiv_1907_03271

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03271.main := by
  intro a b c d e f g h ha hb hc hd he hf hg hh
  unfold titsThree
  nlinarith [sq_nonneg (2*(b-e)+h-a), sq_nonneg (2*(b-f)+h-a),
    sq_nonneg (2*(c-e)+h-a), sq_nonneg (2*(c-g)+h-a),
    sq_nonneg (2*(d-f)+h-a), sq_nonneg (2*(d-g)+h-a), mul_nonneg ha hh,
    sq_nonneg a, sq_nonneg h]
