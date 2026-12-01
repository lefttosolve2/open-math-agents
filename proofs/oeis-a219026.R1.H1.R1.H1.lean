import OMAReductions.R_oeis_a219026_R1_H1_R1
import Mathlib

/-! Each `n ≤ 1000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a219026_R1_H1_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨151, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨211, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨157, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨101, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨151, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨277, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨101, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨89, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨241, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨103, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨211, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨97, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨167, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨227, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨137, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨277, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨151, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨97, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨109, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨97, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨109, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨59, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨107, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨139, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨103, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨127, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨83, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨181, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨151, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨103, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨107, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨157, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨199, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨97, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨191, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨421, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨71, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨103, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨107, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨163, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨97, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨107, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
  · refine ⟨67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h1; decide
