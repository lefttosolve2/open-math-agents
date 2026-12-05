import OMAStatements.S_mo_434656

namespace OMA.P_mo_434656

open OMA.S_mo_434656
open Polynomial

theorem solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have hm1 : (X ^ n + C s : ℂ[X]).Monic := monic_X_pow_add_C s hn.ne'
  have hm2 : (X ^ n - C s : ℂ[X]).Monic := monic_X_pow_sub_C s hn.ne'
  have hm12 : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]).Monic :=
    monic_X_pow_sub_C (s ^ 2) (by omega)
  have hprod : (X ^ n + C s : ℂ[X]) * (X ^ n - C s) = X ^ (2 * n) - C (s ^ 2) := by
    rw [map_pow, two_mul, pow_add]; ring
  have hdvd1 : (X ^ n + C s) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd hm1, sub_modByMonic, h1, sub_self]
  have hdvd2 : (X ^ n - C s) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd hm2, sub_modByMonic, h2, sub_self]
  have hcop : IsCoprime (X ^ n + C s : ℂ[X]) (X ^ n - C s) := by
    refine ⟨C ((2 * s)⁻¹), -C ((2 * s)⁻¹), ?_⟩
    have h2s : (2 * s : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hs
    have hcalc : C ((2 * s)⁻¹) * (X ^ n + C s) + -C ((2 * s)⁻¹) * (X ^ n - C s) =
        C ((2 * s)⁻¹ * (2 * s)) := by
      rw [map_mul, map_mul, map_ofNat]
      ring
    rw [hcalc, inv_mul_cancel₀ h2s, map_one]
  have hdvd12 : (X ^ (2 * n) - C (s ^ 2)) ∣ P - Q := by
    rw [← hprod]
    exact hcop.mul_dvd hdvd1 hdvd2
  have hsub0 : (P - Q) %ₘ (X ^ (2 * n) - C (s ^ 2)) = 0 :=
    (modByMonic_eq_zero_iff_dvd hm12).mpr hdvd12
  rw [sub_modByMonic] at hsub0
  exact sub_eq_zero.mp hsub0

end OMA.P_mo_434656

theorem OMA.solution : type_of% @OMA.S_mo_434656.main :=
  OMA.P_mo_434656.solution
