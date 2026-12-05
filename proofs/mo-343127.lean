import OMAStatements.S_mo_343127
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_343127.main := by
  dsimp
  constructor
  · intro x y
    apply Prod.ext
    · simp
      ring
    · simp
  constructor
  · intro x
    apply Prod.ext <;> simp
    ring
    abel
  constructor
  · intro x
    rfl
  constructor
  · intro x hx
    apply Prod.ext
    · simp [hx]
    · simp
  · intro x hx hfix
    have h := congrArg Prod.fst hfix
    simp at h
    have hz : (1 : ZMod 2) = 0 := by
      apply add_left_cancel (a := x.1)
      grind
    norm_num at hz
