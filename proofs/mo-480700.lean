import OMAStatements.S_mo_480700
import Mathlib
open OMA.S_mo_480700
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480700.main) := by
  intro h
  let v : V := !₂[0, 2, 1]
  have hv : v ≠ 0 := by
    intro hz
    have hx := congrArg (fun x : V => x 1) hz
    norm_num [v] at hx
  let r : PosRoot := ⟨0,1,by decide⟩
  let s : PosRoot := ⟨0,2,by decide⟩
  have hrs : RootLE r s := by
    change (0 : Fin 3) ≤ 0 ∧ (1 : Fin 3) ≤ 2
    decide
  have hh := (h v hv r s 1 1 one_ne_zero one_ne_zero).2 hrs
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at hh
  have hn : (2 : Fin 3) ≠ 0 := by decide
  have he : (![0,2,1] : Fin 3 → ℂ) 2 = 1 := rfl
  norm_num [act, v, r, s, Fin.sum_univ_three, hn, he] at hh
