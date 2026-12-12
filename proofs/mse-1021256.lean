import OMAStatements.S_mse_1021256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1021256.main := by
  intro K U V _ _ _ _ _ T
  constructor
  · intro h
    exact LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.mpr h)
  · rintro ⟨S, hS⟩ x y hxy
    have hx := LinearMap.congr_fun hS x
    have hy := LinearMap.congr_fun hS y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    calc x = S (T x) := hx.symm
      _ = S (T y) := by rw [hxy]
      _ = y := hy
