import OMAStatements.S_mo_215575
import Mathlib

open OMA.S_mo_215575

theorem OMA.solution : type_of% @OMA.S_mo_215575.main := by
  intro f φ z hf hφ hφ_holo hφ' hfz
  let A : ℂ →L[ℝ] ℂ := fderiv ℝ f (φ z)
  let B : ℂ →L[ℝ] ℂ := fderiv ℝ φ z
  have hcomp : fderiv ℝ (f ∘ φ) z = A.comp B := by
    dsimp only [A, B]
    exact (hf.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  let a : ℂ := B 1
  have ha : a ≠ 0 := by
    dsimp only [a, B]
    exact hφ'
  have hBI : B Complex.I = Complex.I * a := by
    simpa [a, B] using hφ_holo 1
  have hdecomp : a.re • (1 : ℂ) + a.im • Complex.I = a := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hdecompI : Complex.I * a = a.re • Complex.I - a.im • (1 : ℂ) := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hAa : A a = (a.re : ℂ) * A 1 + (a.im : ℂ) * A Complex.I := by
    calc
      A a = A (a.re • (1 : ℂ) + a.im • Complex.I) := by rw [hdecomp]
      _ = a.re • A 1 + a.im • A Complex.I := by
        rw [map_add, map_smul, map_smul]
      _ = (a.re : ℂ) * A 1 + (a.im : ℂ) * A Complex.I := by
        simp only [Complex.real_smul]
  have hAIa : A (Complex.I * a) =
      (a.re : ℂ) * A Complex.I - (a.im : ℂ) * A 1 := by
    calc
      A (Complex.I * a) = A (a.re • Complex.I - a.im • (1 : ℂ)) := by
        rw [hdecompI]
      _ = a.re • A Complex.I - a.im • A 1 := by
        rw [map_sub, map_smul, map_smul]
      _ = (a.re : ℂ) * A Complex.I - (a.im : ℂ) * A 1 := by
        simp only [Complex.real_smul]
  have hD1 : fderiv ℝ (f ∘ φ) z 1 = A a := by
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply]
    rfl
  have hDI : fderiv ℝ (f ∘ φ) z Complex.I = A (Complex.I * a) := by
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hBI]
  have ha_expand : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I :=
    (Complex.re_add_im a).symm
  have hstar : star a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.star_def]
  have hfz_comp : fz (f ∘ φ) z = a * fz f (φ z) := by
    rw [fz, fz, hD1, hDI, hAa, hAIa]
    change (1 / 2 : ℂ) *
        ((a.re : ℂ) * A 1 + (a.im : ℂ) * A Complex.I -
          Complex.I * ((a.re : ℂ) * A Complex.I - (a.im : ℂ) * A 1)) =
      a * ((1 / 2 : ℂ) * (A 1 - Complex.I * A Complex.I))
    conv_rhs => rw [ha_expand]
    ring_nf
    simp [Complex.I_mul_I, Complex.I_sq]
    ring
  have hfbarz_comp : fbarz (f ∘ φ) z = star a * fbarz f (φ z) := by
    rw [fbarz, fbarz, hD1, hDI, hAa, hAIa]
    change (1 / 2 : ℂ) *
        ((a.re : ℂ) * A 1 + (a.im : ℂ) * A Complex.I +
          Complex.I * ((a.re : ℂ) * A Complex.I - (a.im : ℂ) * A 1)) =
      star a * ((1 / 2 : ℂ) * (A 1 + Complex.I * A Complex.I))
    rw [hstar]
    ring_nf
    simp [Complex.I_mul_I, Complex.I_sq]
    ring
  simp only [beltrami]
  rw [hfbarz_comp, hfz_comp]
  change star a * fbarz f (φ z) / (a * fz f (φ z)) =
    (fbarz f (φ z) / fz f (φ z)) * star a / a
  field_simp [ha, hfz] <;> ring
