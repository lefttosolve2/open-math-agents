import OMAStatements.S_mo_394425
import Mathlib.Tactic

namespace OMA.P_mo_394425

open Polynomial

lemma main_proof : type_of% @OMA.S_mo_394425.main := by
  intro K _ _ p hp hchar hp3 b hnsq _
  let u : K[X] := X ^ p - X
  let F : K[X] := u ^ 3 + C b
  have hb0 : b ≠ 0 := by
    intro hb
    exact hnsq ⟨0, by simp [hb]⟩
  have h30 : (3 : K) ≠ 0 := by
    intro h3
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp (by simpa using h3)
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hu_deg : u.natDegree = p := by
    have hlt : (X : K[X]).natDegree < (X ^ p : K[X]).natDegree := by
      simp
      omega
    exact natDegree_sub_eq_left_of_natDegree_lt hlt |>.trans (natDegree_X_pow p)
  have hu_monic : u.Monic := by
    have hlt : (X : K[X]).degree < (X ^ p : K[X]).degree := by
      simp only [degree_X_pow, degree_X]
      exact_mod_cast (by omega : 1 < p)
    exact (monic_X_pow p).sub_of_left hlt
  have hF_deg : F.natDegree = 3 * p := by
    have hu3_deg : (u ^ 3).natDegree = 3 * p := by
      rw [hu_monic.natDegree_pow, hu_deg]
    have hlt : (C b : K[X]).natDegree < (u ^ 3).natDegree := by
      rw [natDegree_C, hu3_deg]
      omega
    exact (natDegree_add_eq_left_of_natDegree_lt hlt).trans hu3_deg
  have hdu : derivative u = -1 := by
    simp only [u, map_sub, derivative_X_pow, derivative_X]
    rw [CharP.cast_eq_zero K p, map_zero, zero_mul, zero_sub]
  have hu_sep : ∀ a : K, (u - C a).Separable := by
    intro a
    rw [Polynomial.Separable]
    have hd : derivative (u - C a) = -1 := by
      rw [map_sub, derivative_C, sub_zero, hdu]
    rw [hd]
    exact ⟨0, -1, by ring⟩
  have hF_sep : F.Separable := by
    rw [Polynomial.Separable]
    have hdF : derivative F = C (-3 : K) * u ^ 2 := by
      simp only [F, map_add, derivative_pow, derivative_C, add_zero, hdu,
        Nat.cast_ofNat, map_neg, map_ofNat]
      ring
    rw [hdF]
    refine ⟨C (b⁻¹), C (b⁻¹ * 3⁻¹) * u, ?_⟩
    have h1 : C b⁻¹ * F + C (b⁻¹ * 3⁻¹) * u * (C (-3 : K) * u ^ 2) =
        C (b⁻¹ * b) + C (b⁻¹ * (3⁻¹ * (-3 : K)) + b⁻¹) * u ^ 3 := by
      simp only [F, map_mul, map_add, map_neg]
      ring
    rw [h1, inv_mul_cancel₀ hb0, mul_neg, inv_mul_cancel₀ h30, mul_neg, mul_one,
      neg_add_cancel, map_zero, zero_mul, add_zero, map_one]
  have hu_ne : u ≠ X ^ p := by
    intro h
    have hX0 : (X : K[X]) = 0 := sub_eq_self.mp h
    exact X_ne_zero hX0
  exact ⟨u, F, rfl, hF_sep, hF_deg, hu_deg, hu_sep, hu_ne⟩

end OMA.P_mo_394425

theorem OMA.solution : type_of% @OMA.S_mo_394425.main :=
  OMA.P_mo_394425.main_proof
