import OMAStatements.S_mo_513707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = 0 := by
    calc b = ((2:ℤ) • a-(3:ℤ) • b+(2:ℤ) • c) - (2:ℤ) • (a-(2:ℤ) • b+c) := by abel
      _ = 0 := by rw [h₆, h₇]; simp
  have ha : a = 0 := by
    calc a = b - (-a+b) := by abel
      _ = 0 := by rw [h₁, hb]; simp
  have hc : c = 0 := by
    calc c = (a-(2:ℤ) • b+c) - a + (2:ℤ) • b := by abel
      _ = 0 := by rw [h₇, ha, hb]; simp
  have hd : d = 0 := by
    calc d = (-(3:ℤ) • b+c+d) + (3:ℤ) • b - c := by abel
      _ = 0 := by rw [h₂, hb, hc]; simp
  exact ⟨ha, hb, hc, hd⟩
