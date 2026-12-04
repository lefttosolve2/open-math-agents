import OMAStatements.S_arxiv_2312_02100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_02100.main := by
  intro R _ p hp _ t D B htD htB hDB hD
  have h1 : (t * D + B) ^ p = t ^ p * D + B ^ p := by
    rw [add_pow_char_of_commute p (htB.mul_left hDB), htD.mul_pow, hD]
  refine ⟨h1, ?_⟩
  rw [h1, mul_add, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  abel
