import OMAStatements.S_mo_403787
import Mathlib

open MvPolynomial

/-- Over `ℂ`, `p² + q² = 1` forces `p` and `q` to be constant: `(p + iq)(p - iq) = 1`. -/
theorem OMA.core403787 (n : ℕ) (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    p.totalDegree = 0 ∧ q.totalDegree = 0 := by
  have hI : (C Complex.I : MvPolynomial (Fin n) ℂ) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I]
    simp
  have hfac : (p + C Complex.I * q) * (p - C Complex.I * q) = 1 := by
    linear_combination h - q ^ 2 * hI
  have hune : p + C Complex.I * q ≠ 0 := left_ne_zero_of_mul_eq_one hfac
  have hvne : p - C Complex.I * q ≠ 0 := right_ne_zero_of_mul_eq_one hfac
  have hd := totalDegree_mul_of_isDomain hune hvne
  rw [hfac, totalDegree_one] at hd
  have hu1 : (p + C Complex.I * q).totalDegree = 0 := by omega
  have hu2 : (p - C Complex.I * q).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hu1 hu2
  have h12 : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) + C (1 / 2) = 1 := by
    rw [← C_add]
    norm_num
  have hI2 : (C (-Complex.I / 2) : MvPolynomial (Fin n) ℂ) * C Complex.I
      + C (-Complex.I / 2) * C Complex.I = 1 := by
    rw [← C_mul, ← C_add]
    have e : -Complex.I / 2 * Complex.I + -Complex.I / 2 * Complex.I = 1 := by
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [e, C_1]
  have hp : p = C (1 / 2) * ((p + C Complex.I * q) + (p - C Complex.I * q)) := by
    linear_combination (-p) * h12
  have hq : q = C (-Complex.I / 2) * ((p + C Complex.I * q) - (p - C Complex.I * q)) := by
    linear_combination (-q) * hI2
  constructor
  · rw [hp, hu1, hu2, ← C_add, ← C_mul]
    exact totalDegree_C _
  · rw [hq, hu1, hu2, ← C_sub, ← C_mul]
    exact totalDegree_C _

/-- A real polynomial whose complexification is constant is constant. -/
theorem OMA.real403787 (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (h : (map (algebraMap ℝ ℂ) p).totalDegree = 0) : p = C (p.coeff 0) := by
  have hP := totalDegree_eq_zero_iff_eq_C.1 h
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · have h2 := congrArg (coeff m) hP
    rw [coeff_map, coeff_C, if_neg hm] at h2
    exact (map_eq_zero (algebraMap ℝ ℂ)).1 h2

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  refine ⟨fun n p q h => ?_, fun n p q h => ?_⟩
  · obtain ⟨h1, h2⟩ := OMA.core403787 n p q h
    exact ⟨totalDegree_eq_zero_iff_eq_C.1 h1, totalDegree_eq_zero_iff_eq_C.1 h2⟩
  · have hmap : (map (algebraMap ℝ ℂ) p) ^ 2 + (map (algebraMap ℝ ℂ) q) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, h, map_one]
    obtain ⟨h1, h2⟩ := OMA.core403787 n _ _ hmap
    exact ⟨OMA.real403787 n p h1, OMA.real403787 n q h2⟩
