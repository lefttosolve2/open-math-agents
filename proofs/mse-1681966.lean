import OMAStatements.S_mse_1681966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1681966.main := by
  intro p hp ⟨m, hm⟩
  haveI := Fact.mk hp
  have hp4 : p % 4 ≠ 3 := by
    apply ZMod.exists_sq_eq_neg_one_iff.mp
    have h3p : (3 : ZMod p) ^ p = 3 := ZMod.pow_card 3
    have := congrArg (fun z : ℤ => (z : ZMod p)) hm
    push_cast at this
    rw [ZMod.natCast_self, h3p] at this
    exact ⟨(m : ZMod p), by linear_combination this⟩
  rcases hp.eq_two_or_odd with rfl | hodd
  · have := congrArg (fun z : ℤ => (z : ZMod 4)) hm
    push_cast at this
    revert this
    generalize (m : ZMod 4) = t
    revert t
    decide
  · obtain ⟨j, rfl⟩ : ∃ j, p = 4 * j + 1 := ⟨p / 4, by omega⟩
    have := congrArg (fun z : ℤ => (z : ZMod 4)) hm
    push_cast at this
    rw [pow_succ, pow_mul, show (3 : ZMod 4) ^ 4 = 1 by decide, one_pow] at this
    revert this
    generalize (m : ZMod 4) = t
    generalize ((j : ℕ) : ZMod 4) = s
    revert s t
    decide
