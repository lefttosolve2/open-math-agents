import OMAStatements.S_mo_257399
import Mathlib

open OMA.S_mo_257399

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have hb : ∀ a b : ℂ, e a b ≤ 1 / 2 := by
    intro a b
    unfold e
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    linarith [Complex.abs_arg_le_pi (b / a)]
  have hh := hb (Complex.exp (Real.pi / 4 * Complex.I)) (-Complex.I)
  rw [h] at hh
  linarith [Real.pi_gt_three]
