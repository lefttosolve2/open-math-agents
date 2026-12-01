import OMAStatements.S_mo_168474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 1 at hh
    omega
  let v : Fin n → ℤ := fun j => (if j = a then 1 else 0) - (if j = b then 1 else 0)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro h
    have hh := congrFun h a
    simp [v, hab] at hh
  · intro i
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp [v, ha, hb, hab, Ne.symm hab]
  · intro i
    simp [v, Finset.sum_sub_distrib, hab, Ne.symm hab]
