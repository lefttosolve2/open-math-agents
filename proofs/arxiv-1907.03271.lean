import OMAStatements.S_arxiv_1907_03271
import Mathlib

open OMA.S_arxiv_1907_03271

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03271.main := by
  intro a b c d e f g h ha hb hc hd he hf hg hh
  unfold titsThree
  nlinarith [sq_nonneg (2 * (a - h) + (e + f + g - b - c - d)),
    sq_nonneg (e + f + g - b - c - d), mul_nonneg ha hh,
    sq_nonneg (b - e + g - d), sq_nonneg (e - c + d - f), sq_nonneg (c - b + f - g),
    sq_nonneg (b + e - g - d), sq_nonneg (e + c - d - f), sq_nonneg (c + g - f - b)]
