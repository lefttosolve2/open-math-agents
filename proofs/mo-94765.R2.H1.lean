import OMAReductions.R_mo_94765_R2
import Mathlib

open OMA.S_mo_94765

/-- Witness `n = 1` when the digit sums already differ. -/
theorem ex1 {a b : ℕ} (hb : 1 < b := by omega) (h : digitSum a ≠ digitSum b := by decide +kernel) :
    ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n * a) ≠ digitSum (n * b) :=
  ⟨1, by omega, hb, by simpa using h⟩
/-! The finite range `≤ 60`, case by case with explicit witnesses. -/

theorem OMA.solution : OMA.R_mo_94765_R2.H1 := by
  intro a b hab hN ha hb
  interval_cases b
  · omega
  · interval_cases a
    · omega
  · interval_cases a
    · omega
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨16, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ⟨9, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ⟨8, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ⟨9, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨8, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨8, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨8, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨9, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨13, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨13, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨8, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨6, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨4, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨3, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨9, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · interval_cases a
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · omega
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
    · exact ex1
  · omega
