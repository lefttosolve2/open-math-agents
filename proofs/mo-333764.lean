import OMAStatements.S_mo_333764

open OMA.S_mo_333764
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨(9 : ℤ[X]) * X ^ 4, 3 * X - 9 * X ^ 4, 1 - 9 * X ^ 3, ?_, ?_⟩
    · have h : ((9 : ℤ[X]) * X ^ 4).natDegree = 4 := by
        compute_degree
        norm_num
      omega
    · ring
  · refine ⟨(1 : ℤ[X]) + 6 * X ^ 3, 1 - 6 * X ^ 3, -6 * X ^ 2, ?_, ?_⟩
    · have h : ((1 : ℤ[X]) + 6 * X ^ 3).natDegree = 3 := by
        compute_degree
        norm_num
      omega
    · ring
