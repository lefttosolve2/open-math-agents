import OMAStatements.S_mo_434656
import Mathlib

open Polynomial

lemma opus54_mod_eq_iff (P Q q : ℂ[X]) (hq : q.Monic) : P %ₘ q = Q %ₘ q ↔ q ∣ P - Q := by
  rw [← modByMonic_eq_zero_iff_dvd hq, sub_modByMonic, sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have hn0 : n ≠ 0 := by omega
  have m1 : (X ^ n + C s).Monic := monic_X_pow_add_C s hn0
  have m2 : (X ^ n - C s).Monic := monic_X_pow_sub_C s hn0
  have m3 : (X ^ (2 * n) - C (s ^ 2)).Monic := monic_X_pow_sub_C _ (by omega)
  rw [opus54_mod_eq_iff _ _ _ m1] at h1
  rw [opus54_mod_eq_iff _ _ _ m2] at h2
  rw [opus54_mod_eq_iff _ _ _ m3]
  have hcop : IsCoprime (X ^ n + C s) (X ^ n - C s) := by
    refine ⟨C (1 / (2 * s)), -C (1 / (2 * s)), ?_⟩
    have : C (1 / (2 * s)) * (X ^ n + C s) + -C (1 / (2 * s)) * (X ^ n - C s)
        = C (1 / (2 * s) * (2 * s)) := by
      rw [C_mul, C_mul]; simp only [C_ofNat]; ring
    rw [this, div_mul_cancel₀ (1 : ℂ) (mul_ne_zero two_ne_zero hs), C_1]
  have hprod : (X ^ n + C s) * (X ^ n - C s) = X ^ (2 * n) - C (s ^ 2) := by
    rw [C_pow]; ring
  rw [← hprod]
  exact hcop.mul_dvd h1 h2
