import OMAStatements.S_mo_457464
import Mathlib

lemma pack_identity (x y z B : ℕ) :
    x * (y + B * z) = x * y + B * (x * z) := by
  ring

theorem OMA.solution : type_of% @OMA.S_mo_457464.main := by
  intro x y z B hB hxy
  have hid : x * (y + B * z) = x * y + B * (x * z) := pack_identity x y z B
  constructor
  · cases B
    · trivial
    · simp_all
  · rw [hid, Nat.add_mul_div_left _ _ hB]
    simp [Nat.div_eq_of_lt hxy]
