import OMAStatements.S_mo_187424
import Mathlib
open OMA.S_mo_187424 MeasureTheory
private lemma fc (c : ℂ) (m : ℤ) : fourierCoeff (fun _ : T => c) m = if m = 0 then c else 0 := by
  let p : Polynomial ℂ := Polynomial.C c
  have hp := Polynomial.fourierCoeff_toAddCircle p m
  have he : (Polynomial.toAddCircle p : T → ℂ) = fun _ => c := by
    funext x
    simp [p, Polynomial.toAddCircle]
  rw [← he, hp]
  by_cases h : m = 0
  · simp [h,p]
  · have hh : m.natAbs ≠ 0 := by omega
    simp [p,Polynomial.coeff_C,h,hh,Ne.symm hh]
private def D (r : ℝ) : T → M 2 := fun _ => (r : ℂ) • 1
private lemma cf (r : ℝ) (m : ℤ) (i j : Fin 2) : coeff (D r) m i j = if m = 0 then (D r 0) i j else 0 := fc _ _
private lemma en (r : ℝ) (m : ℤ) : energy 1 (D r) m = if m = 0 then 2*r^2 else 0 := by
  by_cases h : m = 0 <;> simp [energy,cf,h,D,Fin.sum_univ_two,Matrix.one_apply] <;> ring
private lemma reg (r : ℝ) : regular 1 (D r) := by
  refine ⟨continuous_const, ?_⟩
  change Summable (fun m => energy 1 (D r) m)
  simp_rw [en]
  exact (hasSum_ite_eq _ _).summable
private lemma hn (r : ℝ) : hs 1 (D r) = Real.sqrt 2 * |r| := by
  simp [hs,en,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq_eq_abs]
private lemma detD (r : ℝ) (x : T) : (D r x).det = (r:ℂ)^2 := by simp [D]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187424.main) := by
  intro H
  obtain ⟨C,hC,h⟩ := H 2 (by decide) 1 (by norm_num)
  let r := C+1
  have hr : 0 < r := by dsimp [r]; linarith
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hp : positiveLoop (D r) := by
    intro m hm i j
    constructor
    · simp [cf,ne_of_lt hm]
    · simp [coeff,D,fc,ne_of_lt hm]
  have A := h (D r) (D 1) (D r) (reg _) (reg _) (reg _) (by intro x; simp [hc,D]) hp
  have hd : invDet (D r) = (r^2)⁻¹ := by simp [invDet,detD,abs_of_pos hr]
  rw [hd, hn, hn, abs_of_pos hr, abs_one] at A
  have B := (le_div_iff₀ (sq_pos_of_pos hr)).mp (show Real.sqrt 2 * 1 ≤ C * (Real.sqrt 2 * r) / r^2 by simpa [div_eq_mul_inv] using A)
  have hh : 0 < Real.sqrt 2 := by positivity
  nlinarith [mul_pos (mul_pos hh hr) (show 0 < r-C by dsimp [r]; linarith)]
