import OMAStatements.S_mo_403787
import Mathlib.Algebra.MvPolynomial.Nilpotent

namespace OMA.P_mo_403787
open OMA.S_mo_403787 MvPolynomial

private lemma complex_case (n : ℕ) (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  have hfac : (p + C Complex.I * q) * (p - C Complex.I * q) = 1 := by
    have hI : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    calc (p + C Complex.I * q) * (p - C Complex.I * q)
        = p ^ 2 - (C Complex.I) ^ 2 * q ^ 2 := by ring
      _ = p ^ 2 - (-1) * q ^ 2 := by rw [hI]
      _ = p ^ 2 + q ^ 2 := by ring
      _ = 1 := h
  have hu1 : IsUnit (p + C Complex.I * q) := isUnit_iff_exists_inv.mpr ⟨p - C Complex.I * q, hfac⟩
  have hu2 : IsUnit (p - C Complex.I * q) :=
    isUnit_iff_exists_inv.mpr ⟨p + C Complex.I * q, (mul_comm (p - C Complex.I * q) (p + C Complex.I * q)).trans hfac⟩
  obtain ⟨r₁, _, hr₁⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu1
  obtain ⟨r₂, _, hr₂⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu2
  have hp : p = C ((r₁ + r₂) / 2) := by
    have h2 : (2 : MvPolynomial (Fin n) ℂ) * p = C (r₁ + r₂) := by
      rw [map_add, ← hr₁, ← hr₂]; ring
    have h2' : C (2 : ℂ) * p = C (r₁ + r₂) := by rwa [map_ofNat]
    calc p = C ((2 : ℂ)⁻¹) * (C (2 : ℂ) * p) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul]
      _ = C ((2 : ℂ)⁻¹) * C (r₁ + r₂) := by rw [h2']
      _ = C ((r₁ + r₂) / 2) := by rw [← map_mul, div_eq_inv_mul]
  have hq : q = C ((r₁ - r₂) / (2 * Complex.I)) := by
    have h2I : C (2 * Complex.I) * q = C (r₁ - r₂) := by
      rw [map_sub, ← hr₁, ← hr₂, map_mul]
      simp only [map_ofNat]
      ring
    have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    calc q = C ((2 * Complex.I)⁻¹) * (C (2 * Complex.I) * q) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
      _ = C ((2 * Complex.I)⁻¹) * C (r₁ - r₂) := by rw [h2I]
      _ = C ((r₁ - r₂) / (2 * Complex.I)) := by rw [← map_mul, div_eq_inv_mul]
  constructor
  · rw [hp]; simp [MvPolynomial.coeff_C]
  · rw [hq]; simp [MvPolynomial.coeff_C]

theorem solution :
    (∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℂ), p ^ 2 + q ^ 2 = 1 →
        p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0)) ∧
      (∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℝ), p ^ 2 + q ^ 2 = 1 →
        p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0)) := by
  refine ⟨complex_case, fun n p q h => ?_⟩
  let φ : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℂ := MvPolynomial.map Complex.ofRealHom
  have hC : (φ p) ^ 2 + (φ q) ^ 2 = 1 := by
    have := congrArg φ h
    simpa [φ] using this
  obtain ⟨hpC, hqC⟩ := complex_case n (φ p) (φ q) hC
  have hinj : Function.Injective φ := MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  have hcoeff : ∀ r : MvPolynomial (Fin n) ℝ, C ((φ r).coeff 0) = φ (C (r.coeff 0)) := by
    intro r
    simp [φ, MvPolynomial.coeff_map, MvPolynomial.map_C]
  rw [hcoeff p] at hpC
  rw [hcoeff q] at hqC
  exact ⟨hinj hpC, hinj hqC⟩

end OMA.P_mo_403787

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := OMA.P_mo_403787.solution
