import OMAStatements.S_mo_336187
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M B bracket
  constructor
  · rintro ⟨hs, hi⟩
    have s1 := hs ![1,0] ![0,1]
    have i1 := hi ![1,0] ![0,1] ![1,0]
    have i2 := hi ![1,0] ![0,1] ![0,1]
    simp [B, bracket] at s1 i1 i2
    have h2 : (2:ℂ) * M 0 1 = 0 := by linear_combination s1 + i1
    have h01 : M 0 1 = 0 := by simpa using h2
    exact ⟨h01, by rw [← s1, h01], i2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun u v => ?_, fun u v w => ?_⟩ <;> simp [B, bracket, h1, h2, h3] <;> ring
