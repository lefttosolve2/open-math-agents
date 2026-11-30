import OMAStatements.S_mo_191932
import Mathlib

open OMA.S_mo_191932

theorem OMA.mo191932_s1 (a b c : ℤ) : S 1 a b c = 0 := by
  unfold S; ring

theorem OMA.mo191932_s3 (a b c : ℤ) : S 3 a b c = 24 * (a * b * c) := by
  unfold S; ring

theorem OMA.mo191932_s7 (a b c : ℤ) : S 7 a b c = -56 * (a * b * c) * Q a b c := by
  unfold S Q; ring

theorem OMA.solution : type_of% @OMA.S_mo_191932.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d e f
    refine ⟨by rw [OMA.mo191932_s1, OMA.mo191932_s1], ?_⟩
    intro h1 h2
    refine ⟨by rw [OMA.mo191932_s3, OMA.mo191932_s3, h1], ?_⟩
    rw [OMA.mo191932_s7, OMA.mo191932_s7, h1, h2]
  · decide +kernel
