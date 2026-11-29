import OMAStatements.S_mo_380253
import Mathlib

open OMA.S_mo_380253

theorem OMA.solution : type_of% @OMA.S_mo_380253.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h5⟩ := hn
  interval_cases n <;>
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.prod_range_succ, Fin.succAbove,
      T, Nat.choose, Nat.factorial, Fin.val_succ] <;> norm_num
