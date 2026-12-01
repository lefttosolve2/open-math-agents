import OMAReductions.R_OeisA234642_conjecture_R2_H2_R1
import Mathlib

/-! Each `t ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H2_R1.H1 := by
  intro t h0 h1 hN
  interval_cases t
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨47, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨73, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨103, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨109, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
