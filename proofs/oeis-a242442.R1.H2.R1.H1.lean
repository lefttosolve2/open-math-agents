import OMAReductions.R_oeis_a242442_R1_H2_R1
import Mathlib

/-! Each `n ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a242442_R1_H2_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exfalso; omega
  · refine ⟨25, 1, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 9, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 7, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 11, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 11, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 3, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 11, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 9, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨13, 13, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 11, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 13, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 11, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 9, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨21, 13, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 9, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 7, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 9, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 3, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 11, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 7, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 15, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 15, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 7, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 7, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 3, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 5, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 15, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 17, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 5, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 17, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 17, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨21, 17, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 13, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 17, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 3, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨5, 19, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 19, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 19, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 1, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 7, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 19, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 3, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 5, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨25, 15, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 19, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 7, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 3, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 3, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨5, 21, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 21, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 21, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 1, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 15, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨25, 13, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 21, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 7, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 13, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨25, 21, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 21, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨5, 23, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 23, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨13, 23, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 23, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 3, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 23, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 23, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 5, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 7, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 1, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 23, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 21, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 1, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 15, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 1, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨5, 25, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 25, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 17, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 7, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 19, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 1, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 17, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 15, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 23, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 23, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 5, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨27, 3, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 7, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 1, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 5, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 27, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 5, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 11, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 23, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨33, 1, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 27, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 1, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 9, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 3, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 27, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 5, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 13, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 7, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨39, 15, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨5, 29, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 27, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 25, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨25, 27, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 1, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 29, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨29, 1, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 17, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 27, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 7, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 23, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 25, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 21, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨37, 13, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 19, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 9, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 23, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨5, 31, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 31, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 31, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 25, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 31, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 5, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 11, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 31, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 11, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 31, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 25, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 17, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 15, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 1, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 5, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 29, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 19, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 13, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 27, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 19, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨35, 23, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 29, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 31, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 17, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 19, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 33, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 3, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 31, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 33, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 33, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 7, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 1, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 9, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 31, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 33, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 1, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 23, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 3, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 29, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 33, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 13, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨25, 11, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨27, 23, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 11, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨5, 35, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 35, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 35, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 35, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 35, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 17, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 1, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 35, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 31, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 33, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 35, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 35, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 11, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 35, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 35, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 23, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨29, 35, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨3, 13, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 35, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 3, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 35, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 9, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 31, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 1, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 11, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 37, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 31, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 35, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨29, 35, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 35, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 37, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 37, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 37, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 29, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 17, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 37, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 29, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨25, 27, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 23, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 37, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 21, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 31, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 15, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 11, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨31, 11, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 7, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 15, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 29, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 37, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 37, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 35, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 33, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 39, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 19, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 23, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 17, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 11, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 31, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 29, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 35, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 29, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 39, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 11, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 3, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 33, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 39, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 25, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 15, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 7, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 39, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 37, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨27, 3, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 1, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 17, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 3, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 17, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 3, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 31, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 1, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 5, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 39, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 37, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 27, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 29, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 5, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 39, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 35, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 33, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · exact ⟨5, 41, -1, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exfalso; omega
  · refine ⟨1, 41, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 37, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 25, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 25, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 13, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 35, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 37, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 1, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 25, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 41, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 1, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 3, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 1, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 39, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 5, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 15, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 15, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 33, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 41, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨29, 15, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 35, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 35, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 3, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 31, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 7, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 5, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 7, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 21, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 39, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨25, 35, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 21, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨23, 1, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 19, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 13, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 13, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 9, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 37, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 19, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 33, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨21, 41, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 17, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 17, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 31, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 35, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 35, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨25, 5, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 1, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 31, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 31, 143, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 41, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 11, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 33, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 11, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 37, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 43, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 43, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 43, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 41, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 41, 65, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 43, 17, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 23, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨11, 39, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 21, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 7, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 33, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 125, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 25, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨51, 35, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 19, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 43, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 13, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 21, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 43, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 27, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 27, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 13, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 39, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 43, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 9, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 9, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 17, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨17, 25, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 43, 35, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 17, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨15, 13, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 17, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 39, 95, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 43, 41, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 29, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 29, 161, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨19, 19, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 1, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨25, 43, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 41, 77, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 3, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 3, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 35, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 15, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 11, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 101, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 15, 203, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 35, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 5, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 5, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 23, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 23, 185, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 25, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 31, 155, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 21, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 43, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 41, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 25, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 43, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 41, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 27, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 19, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 37, 119, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 27, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 19, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 27, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨9, 19, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨3, 13, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨5, 13, 209, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 43, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨13, 7, 215, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨1, 39, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
  · exfalso; omega
  · refine ⟨7, 43, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | decide
