import OMAStatements.S_arxiv_2312_02100
import Mathlib

/-!
Since `t D` and `B` commute and the characteristic is `p`, `(t D + B)^p = (t D)^p + B^p`, and
`(t D)^p = t^p D^p = t^p D`. For the second identity, `t^(p - 1) (t D) = t^p D` cancels.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_02100.main := by
  intro R _ p _ _ t D B htD htB hDB hD
  have h1 : (t * D + B) ^ p = t ^ p * D + B ^ p := by
    rw [add_pow_char_of_commute p (htB.mul_left hDB), htD.mul_pow, hD]
  refine ⟨h1, ?_⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  rw [h1, mul_add, ← mul_assoc, ← pow_succ, hp1, add_sub_add_left_eq_sub]
