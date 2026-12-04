import OMAStatements.S_mo_434656
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have hn' : n ≠ 0 := hn.ne'
  have m1 : (X ^ n + C s : ℂ[X]).Monic := monic_X_pow_add_C s hn'
  have m2 : (X ^ n - C s : ℂ[X]).Monic := monic_X_pow_sub_C s hn'
  have m3 : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]).Monic :=
    monic_X_pow_sub_C (s ^ 2) (by omega)
  have d1 : (X ^ n + C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd m1, sub_modByMonic, h1, sub_self]
  have d2 : (X ^ n - C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd m2, sub_modByMonic, h2, sub_self]
  have hc : IsCoprime (X ^ n + C s : ℂ[X]) (X ^ n - C s) := by
    have h2s : (2 * s) ≠ 0 := mul_ne_zero two_ne_zero hs
    have key : (C ((2 * s)⁻¹) : ℂ[X]) * (C s + C s) = 1 := by
      rw [← C_add, ← C_mul, ← two_mul, inv_mul_cancel₀ h2s, C_1]
    refine ⟨C ((2 * s)⁻¹), -C ((2 * s)⁻¹), ?_⟩
    linear_combination key
  have hprod : (X ^ n + C s : ℂ[X]) * (X ^ n - C s) = X ^ (2 * n) - C (s ^ 2) := by
    rw [C_pow]
    ring
  have d3 : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]) ∣ P - Q := by
    rw [← hprod]
    exact hc.mul_dvd d1 d2
  exact modByMonic_eq_of_dvd_sub m3 d3
