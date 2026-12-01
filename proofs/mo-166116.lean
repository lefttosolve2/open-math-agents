import OMAStatements.S_mo_166116
import Mathlib

open OMA.S_mo_166116

theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  constructor
  · intro i
    fin_cases i <;> norm_num [u, v]
  constructor
  · norm_num [Fin.sum_univ_two, u, v]
  · rintro ⟨s, hs, q, hu, hv⟩
    have hz : s * q 1 = 0 := (hu 1).symm
    have hq := (mul_eq_zero.mp hz).resolve_left hs
    have h := hv 1
    norm_num [v, hq] at h