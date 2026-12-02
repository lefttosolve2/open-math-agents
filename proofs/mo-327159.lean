import OMAStatements.S_mo_327159
import Mathlib

open OMA.S_mo_327159 in
theorem OMA.solution : type_of% @OMA.S_mo_327159.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂
  rw [Complex.ext_iff]
  simp only [pow_two, Complex.mul_re, Complex.mul_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
