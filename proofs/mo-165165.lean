import OMAStatements.S_mo_165165
import Mathlib

open MvPolynomial Finsupp

namespace OMA.X_mo_165165

private theorem eval_axis (P : MvPolynomial (Fin 2) ℝ) (hP : P.IsHomogeneous 2)
    (i : Fin 2) : eval (Pi.single i 1) P = coeff (single i 2) P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Finset.sum_eq_single (single i 2)]
  · rw [eval_monomial, prod_fintype _ _ (by simp)]
    simp [Pi.single_apply, single_apply, apply_ite]
  · intro d hd hdi
    have hdegree := hP.degree_eq_sum_deg_support hd
    change 2 = (d.sum fun _ e => e) at hdegree
    rw [sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdegree
    rw [eval_monomial, prod_fintype _ _ (by simp), Fin.prod_univ_two]
    fin_cases i
    · have hne : d 1 ≠ 0 := by
        intro hz
        apply hdi
        ext j
        fin_cases j <;> simp_all
      have hh : Pi.single (M := fun _ : Fin 2 => ℝ) 0 1 1 = 0 := by simp
      change coeff d P * (Pi.single (M := fun _ : Fin 2 => ℝ) 0 1 0 ^ d 0 * Pi.single (M := fun _ : Fin 2 => ℝ) 0 1 1 ^ d 1) = 0
      rw [hh, zero_pow hne, mul_zero, mul_zero]
    · have hne : d 0 ≠ 0 := by
        intro hz
        apply hdi
        ext j
        fin_cases j <;> simp_all
      have hh : Pi.single (M := fun _ : Fin 2 => ℝ) 1 1 0 = 0 := by simp
      change coeff d P * (Pi.single (M := fun _ : Fin 2 => ℝ) 1 1 0 ^ d 0 * Pi.single (M := fun _ : Fin 2 => ℝ) 1 1 1 ^ d 1) = 0
      rw [hh, zero_pow hne, zero_mul, mul_zero]
  · intro h
    rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
    rfl

private theorem eval_sos_nonneg (v : Fin 2 → ℝ) (q : List (MvPolynomial (Fin 2) ℝ)) :
    0 ≤ eval v ((q.map fun p => p ^ 2).sum) := by
  induction q with
  | nil => simp
  | cons p q ih =>
    simpa using add_nonneg (sq_nonneg (eval v p)) ih

end OMA.X_mo_165165

open OMA.X_mo_165165 in
theorem OMA.solution : type_of% @OMA.S_mo_165165.main := by
  intro H
  let a : Fin 2 → ℝ := ![0, 1]
  obtain ⟨h,q,hh,hl,he,hq⟩ := H 2 1 (by decide) a (by
    intro i
    fin_cases i <;> norm_num [a])
  have h00 : (h 0).IsHomogeneous 0 := hh 0
  have h10 : (h 1).IsHomogeneous 2 := hh 1
  have hzero : h 0 = C (h 0).constantCoeff :=
    totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr h00)
  have ha0 : (h 0).constantCoeff = 0 := by
    have hz := he 0
    rw [hzero] at hz
    simpa [a] using hz
  have hz : h 0 = 0 := by rw [hzero,ha0,map_zero]
  have hq' : h 1 = (q.map fun p => p ^ 2).sum := by
    simpa [Fin.sum_univ_two,hz] using hq
  have hx : coeff (single (0 : Fin 2) 2) (h 1) = 1 := by
    have hval : eval (Pi.single (0 : Fin 2) 1) (h 1) = 1 := he 1
    rw [eval_axis _ h10] at hval
    exact hval
  have hcoeff (i : Fin 2) : coeff 0 (pderiv i (pderiv i (h 1))) =
      coeff (single i 2) (h 1) * 2 := by
    rw [coeff_pderiv, coeff_pderiv, zero_add, ← single_add]
    norm_num
  have hl' := congrArg (coeff 0) (hl 1)
  rw [coeff_sum, Fin.sum_univ_two, hcoeff, hcoeff, coeff_zero, hx] at hl'
  have hy : coeff (single (1 : Fin 2) 2) (h 1) = -1 := by linarith
  have hnon := eval_sos_nonneg (Pi.single (1 : Fin 2) 1) q
  rw [← hq', eval_axis _ h10, hy] at hnon
  norm_num at hnon
