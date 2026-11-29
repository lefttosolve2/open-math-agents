import OMAStatements.S_mo_362173
import Mathlib

open OMA.S_mo_362173 in
theorem OMA.solution : type_of% @OMA.S_mo_362173.main := by
  intro p a b c x y z
  have e00 : ∀ a b c : ZMod p, U a b c 0 0 = 1 := fun _ _ _ => rfl
  have e01 : ∀ a b c : ZMod p, U a b c 0 1 = a := fun _ _ _ => rfl
  have e02 : ∀ a b c : ZMod p, U a b c 0 2 = c := fun _ _ _ => rfl
  have e10 : ∀ a b c : ZMod p, U a b c 1 0 = 0 := fun _ _ _ => rfl
  have e11 : ∀ a b c : ZMod p, U a b c 1 1 = 1 := fun _ _ _ => rfl
  have e12 : ∀ a b c : ZMod p, U a b c 1 2 = b := fun _ _ _ => rfl
  have e20 : ∀ a b c : ZMod p, U a b c 2 0 = 0 := fun _ _ _ => rfl
  have e21 : ∀ a b c : ZMod p, U a b c 2 1 = 0 := fun _ _ _ => rfl
  have e22 : ∀ a b c : ZMod p, U a b c 2 2 = 1 := fun _ _ _ => rfl
  constructor
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, e00, e01, e02, e12, e22] at h02
    linear_combination h02
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, e00, e01, e02, e10, e11, e12, e20, e21, e22] <;>
      first
        | ring1
        | linear_combination h
