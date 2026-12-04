import OMAStatements.S_mo_57310
import Mathlib
open OMA.S_mo_57310

lemma h_b4 : b ^ 4 = 1 := by
  ext p <;> simp [b, pow_succ]

lemma h_ab4 : (a * b) ^ 4 = 1 := by
  ext p <;> simp [a, b, pow_succ]

lemma h_step (x y : ℤ) : (a * b ^ 2) (x,y) = (x-1,y-1) := by
  change (-(1-x), -(1-y)) = (x-1,y-1)
  congr 1 <;> ring

lemma h_pows (n : ℕ) : ((a*b^2)^n) (0,0) = (-(n:ℤ),-(n:ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, h_step]
    simp [sub_eq_add_neg, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, h_b4, h_ab4, h_pows⟩
  ext p <;> simp [a, pow_two]
