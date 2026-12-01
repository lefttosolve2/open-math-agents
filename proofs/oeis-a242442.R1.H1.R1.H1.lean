import OMAReductions.R_oeis_a242442_R1_H1_R1
import Mathlib

/-! Each `n ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a242442_R1_H1_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · refine ⟨5, 3, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨9, 11, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 11, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 11, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 11, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 11, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 5, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨29, 3, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 13, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 5, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 9, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 13, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 11, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 7, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨35, 7, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 7, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 7, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 3, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 13, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 11, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 15, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 9, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 17, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 9, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 11, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 17, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 17, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 9, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 17, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 5, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 13, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 17, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 15, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 15, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 19, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 19, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 3, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 17, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 3, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 19, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨27, 5, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 1, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 11, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 19, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 9, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 21, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 21, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 3, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 11, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 17, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨37, 5, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 9, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 21, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 3, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 7, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 21, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 5, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 11, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 23, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 23, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨59, 1, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 3, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 9, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 23, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 23, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 5, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 9, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 3, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 25, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 25, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨9, 25, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 25, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 25, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 11, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 1, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 19, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 1, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 25, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 25, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 21, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 17, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 9, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 21, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 25, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 11, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 27, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 27, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 23, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 9, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 5, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 27, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 25, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 1, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 27, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 19, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 27, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 25, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 17, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 25, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨27, 25, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 29, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 29, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨9, 29, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 1, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨27, 7, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 29, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 23, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 21, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 17, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 15, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 15, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 11, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨35, 25, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 23, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 11, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 1, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 27, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 31, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 31, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨9, 31, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 11, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 31, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 15, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 27, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 31, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 7, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 3, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 19, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 15, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 11, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 21, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 15, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 29, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 3, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 31, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 23, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 27, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 15, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨31, 25, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 21, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 5, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 33, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 33, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 5, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 7, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 33, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 17, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 33, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 9, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 27, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 3, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 19, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 13, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 9, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 33, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 23, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 5, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 3, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 31, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 15, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 35, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 15, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 35, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 35, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 7, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 15, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 35, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 35, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 33, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 29, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 13, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 35, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 21, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 19, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 33, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 35, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 35, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 35, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 29, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 33, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 35, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 9, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 1, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 35, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 25, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 35, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 3, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 35, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 27, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 37, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 7, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 31, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 23, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 35, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 15, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 37, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 33, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 33, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 37, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 31, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 21, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 37, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 23, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 33, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 5, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 7, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 37, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨29, 31, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 37, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 31, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 37, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 31, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 23, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 35, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 13, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 39, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 3, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 39, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 39, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 35, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 29, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 39, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 29, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 35, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 37, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 37, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 39, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 39, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 39, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 13, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 9, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 33, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 29, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 7, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 37, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 11, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 33, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 35, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 37, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 5, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 35, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 7, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 37, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 1, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 27, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 41, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 41, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 41, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 39, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 41, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 41, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 35, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 17, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 41, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 39, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 41, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 31, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 31, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 11, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 41, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 35, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 37, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 39, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 27, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 7, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 41, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 35, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 21, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 37, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨29, 9, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 39, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 41, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 31, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 31, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 35, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 1, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨27, 5, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 3, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 17, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨1, 43, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 39, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 43, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 43, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨9, 43, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 43, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 41, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 35, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 35, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 11, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 43, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 25, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 21, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 43, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 43, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 43, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨29, 39, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 43, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 19, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 43, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 41, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 43, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 41, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 1, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 43, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 39, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨41, 31, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 43, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 41, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 41, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 41, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 7, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 43, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 27, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 19, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 43, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 43, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
