import OMAStatements.S_oeis_a049828
import Mathlib

lemma euclAux_zero_right (f a : ℕ) : OMA.S_oeis_a049828.euclAux f a 0 = 0 := by
  cases f <;> simp [OMA.S_oeis_a049828.euclAux]

theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  intro n
  cases n with
  | zero => rfl
  | succ m =>
    simp [OMA.S_oeis_a049828.eucl, OMA.S_oeis_a049828.euclAux, Nat.mod_self, euclAux_zero_right]
