import OMAStatements.S_mo_418738
import Mathlib

open OMA.S_mo_418738

theorem OMA.solution : type_of% @OMA.S_mo_418738.main := by
  have hQ : LineClasses quadric (2, 2) ∅ = ∅ := by
    ext ⟨a,b⟩
    simp [LineClasses, quadric]
    omega
  have hB : LineClasses blowup (3, -1) ∅ = {(0, 1)} := by
    ext ⟨a,b⟩
    simp [LineClasses, blowup]
    refine ⟨fun ⟨h, h'⟩ => ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
    rcases mul_eq_zero.mp (by nlinarith : a * (4*a-3) = 0) with ha | ha <;> omega
  rintro ⟨f, h₁, h₂⟩
  simp [hQ, hB, quadric, blowup] at h₁ h₂
  omega
