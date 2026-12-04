import OMAStatements.S_mo_354730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro s t
    rw [neg_add, Real.exp_add]
  · intro t
    have h := (hasDerivAt_neg t).exp
    convert h using 1
    ring
  · intro t ht
    refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.exp_lt_one_iff]
    linarith
