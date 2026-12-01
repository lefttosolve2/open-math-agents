import OMAStatements.S_arxiv_2312_02100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_02100.main := by
  intro R _ p hp _ t D B htD htB hDB hD
  have hTB : Commute (t * D) B := Commute.mul_left htB hDB
  have h1 : (t * D + B) ^ p = t ^ p * D + B ^ p := by
    rw [add_pow_char_of_commute p hTB, htD.mul_pow, hD]
  refine ⟨h1, ?_⟩
  have h2 : t ^ (p - 1) * (t * D) = t ^ p * D := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  rw [h1, mul_add, h2]
  abel
