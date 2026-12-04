import OMAStatements.S_mo_403787
import Mathlib

open MvPolynomial

namespace OMA.X_mo_403787

private theorem complex_case (n : ℕ) (p q : MvPolynomial (Fin n) ℂ)
    (h : p ^ 2 + q ^ 2 = 1) : p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  have hi : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hprod : (p + C Complex.I * q) * (p - C Complex.I * q) = 1 := by
    calc
      _ = p^2 - (C Complex.I)^2 * q^2 := by ring
      _ = _ := by rw [hi]; simpa using h
  obtain ⟨a,_,ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp
    (isUnit_iff_exists_inv.mpr ⟨_,hprod⟩)
  obtain ⟨b,_,hb⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp
    (isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans hprod⟩)
  have hcoeff (m : Fin n →₀ ℕ) (hm : m ≠ 0) : p.coeff m = 0 ∧ q.coeff m = 0 := by
    have ha' := congrArg (coeff m) ha
    have hb' := congrArg (coeff m) hb
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_C, if_neg (Ne.symm hm)] at ha' hb'
    have hp : p.coeff m = 0 := by linear_combination (1/2 : ℂ)*ha' + (1/2 : ℂ)*hb'
    have hq : Complex.I*q.coeff m = 0 := by linear_combination (1/2 : ℂ)*ha' - (1/2 : ℂ)*hb'
    exact ⟨hp, (mul_eq_zero.mp hq).resolve_left Complex.I_ne_zero⟩
  constructor <;> ext m <;> by_cases hm : m = 0
  · simp [hm]
  · simp [coeff_C, Ne.symm hm, (hcoeff m hm).1]
  · simp [hm]
  · simp [coeff_C, Ne.symm hm, (hcoeff m hm).2]

end OMA.X_mo_403787

open OMA.X_mo_403787 in
theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  refine ⟨complex_case, ?_⟩
  intro n p q h
  let F := MvPolynomial.map (σ := Fin n) Complex.ofRealHom
  have hF : F p ^ 2 + F q ^ 2 = 1 := by
    simpa only [map_add, map_pow, map_one] using congrArg F h
  have hInj : Function.Injective F :=
    MvPolynomial.map_injective _ Complex.ofReal_injective
  obtain ⟨hp,hq⟩ := complex_case n (F p) (F q) hF
  exact ⟨hInj (by simpa [F, MvPolynomial.coeff_map] using hp),
    hInj (by simpa [F, MvPolynomial.coeff_map] using hq)⟩
