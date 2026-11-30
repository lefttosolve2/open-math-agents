import OMAReductions.R_mo_94765_R2
import Mathlib

open OMA.S_mo_94765
/-! The finite range `≤ 60`: one branch per pair, a small witness table by `first`. -/

theorem OMA.solution : OMA.R_mo_94765_R2.H1 := by
  intro a b hab hN ha hb
  interval_cases b <;> interval_cases a <;>
    first
      | omega
      | exact ⟨1, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨6, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨8, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨9, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨13, by norm_num, by norm_num, by decide +kernel⟩
      | exact ⟨16, by norm_num, by norm_num, by decide +kernel⟩
