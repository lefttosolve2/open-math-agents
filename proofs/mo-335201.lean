import OMAStatements.S_mo_335201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B inst s d₀ d₁ ba bb h₀ h₁ hpres hid a b
  have h := hid (d₀ a) b
  simp only [hpres, h₀, h₁] at h
  apply add_left_cancel (a := ba a b)
  simpa only [add_zero] using h.symm
