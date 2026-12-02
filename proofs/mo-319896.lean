import OMAStatements.S_mo_319896
import Mathlib

open OMA.S_mo_319896

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hd n
  constructor
  · intro i hi x
    funext l
    have h₀ : i ≠ i + 1 := by omega
    have h₁ : i ≠ i + 2 := by omega
    have h₂ : i + 1 ≠ i + 2 := by omega
    by_cases h0 : l.val = i <;> by_cases h1 : l.val = i + 1 <;> by_cases h2 : l.val = i + 2
    all_goals try omega
    all_goals
      simp [s, h0, h1, h2, h₀, h₀.symm, h₁, h₁.symm, h₂, h₂.symm, Nat.add_assoc] <;> exact (hd _ _ _).symm
  · intro i j hi hj x hij
    funext l
    have h₀ : i ≠ j := by omega
    have h₁ : i ≠ j + 1 := by omega
    have h₂ : i + 1 ≠ j := by omega
    have h₃ : i + 1 ≠ j + 1 := by omega
    by_cases h0 : l.val = i <;> by_cases h1 : l.val = i + 1 <;>
      by_cases h2 : l.val = j <;> by_cases h3 : l.val = j + 1
    all_goals try omega
    all_goals
      simp [s, h0, h1, h2, h3, h₀, h₀.symm, h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm]
