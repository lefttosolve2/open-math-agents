import OMAStatements.S_mo_403787
import Mathlib

-- Problem: Polynomial solutions of p^2 + q^2 = 1
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Over the complex numbers p^2 + q^2 = (p + i q)(p - i q), so both factors are units of the
-- polynomial ring, hence constants, and p, q are combinations of them. Real polynomials are handled
-- by viewing them as complex ones.

namespace MO403787

open MvPolynomial

lemma const_of_unit {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (h : IsUnit P) :
    ∃ a : ℂ, P = C a := by
  obtain ⟨a, -, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
  exact ⟨a, ha⟩

lemma complex_case {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    (∃ a : ℂ, p = C a) ∧ ∃ b : ℂ, q = C b := by
  have hI : (C Complex.I : MvPolynomial (Fin n) ℂ) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hfac : (p + C Complex.I * q) * (p - C Complex.I * q) = 1 := by
    linear_combination h - q ^ 2 * hI
  obtain ⟨a, ha⟩ := const_of_unit (isUnit_iff_exists_inv.mpr ⟨_, hfac⟩)
  obtain ⟨b, hb⟩ := const_of_unit
    (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hfac⟩)
  have e : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin n) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  have e2 : (C (-Complex.I / 2) : MvPolynomial (Fin n) ℂ) * 2 * C Complex.I = 1 := by
    rw [show (2 : MvPolynomial (Fin n) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul, ← C_mul]
    have h1 : -Complex.I / 2 * 2 * Complex.I = 1 := by
      have h2 := Complex.I_mul_I
      linear_combination -h2
    rw [h1, C_1]
  constructor
  · refine ⟨(1 / 2) * a + (1 / 2) * b, ?_⟩
    rw [C_add, C_mul, C_mul]
    linear_combination (C (1 / 2 : ℂ)) * ha + (C (1 / 2 : ℂ)) * hb - p * e
  · refine ⟨(-Complex.I / 2) * a - (-Complex.I / 2) * b, ?_⟩
    rw [C_sub, C_mul, C_mul]
    linear_combination (C (-Complex.I / 2)) * (ha - hb) - q * e2

lemma eq_C_coeff {R : Type*} [CommSemiring R] {n : ℕ} {P : MvPolynomial (Fin n) R}
    (h : ∃ a : R, P = C a) : P = C (P.coeff 0) := by
  obtain ⟨a, rfl⟩ := h
  rw [coeff_C]
  simp

lemma real_const {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (h : ∃ c : ℂ, MvPolynomial.map (algebraMap ℝ ℂ) p = C c) : p = C (p.coeff 0) := by
  obtain ⟨c, hc⟩ := h
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · have h1 := congrArg (coeff m) hc
    rw [coeff_map, coeff_C, if_neg hm] at h1
    exact (RingHom.injective (algebraMap ℝ ℂ)) (h1.trans (map_zero _).symm)

end MO403787

open MO403787 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  constructor
  · intro n p q h
    obtain ⟨hp, hq⟩ := complex_case p q h
    exact ⟨eq_C_coeff hp, eq_C_coeff hq⟩
  · intro n p q h
    have h' : (MvPolynomial.map (algebraMap ℝ ℂ) p) ^ 2
        + (MvPolynomial.map (algebraMap ℝ ℂ) q) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, h, map_one]
    obtain ⟨hp, hq⟩ := complex_case _ _ h'
    exact ⟨real_const p hp, real_const q hq⟩
