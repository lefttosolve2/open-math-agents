import OMAStatements.S_mo_338023
import Mathlib

namespace G4aux338023

noncomputable def m : Bool → Bool → ℂ → ℂ → ℂ :=
  fun a _ x y => x + cond a (Complex.conjCLE y) y

noncomputable def inv : Bool → ℂ → ℂ :=
  fun a x => cond a (-(Complex.conjCLE x)) (-x)

lemma d1 : fderiv ℝ (m true false 0) 0 = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  have h : m true false 0 = ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    funext y; simp [m]
  rw [h]; exact ContinuousLinearMap.fderiv _

lemma d2 : fderiv ℝ (fun t => m false true t 0) 0 = ContinuousLinearMap.id ℝ ℂ := by
  have h : (fun t => m false true t 0) = id := by
    funext y; simp [m]
  rw [h]; exact fderiv_id

lemma fld (v : ℂ) : OMA.S_mo_338023.field m v = fun _ => v := by
  funext x
  unfold OMA.S_mo_338023.field
  have h : m false false x = fun y => x + y := by
    funext y; simp [m]
  rw [h, fderiv_const_add, fderiv_id']
  rfl

end G4aux338023

open OMA.S_mo_338023 G4aux338023 in
theorem OMA.solution : type_of% @OMA.S_mo_338023.main := by
  refine ⟨G4aux338023.m, G4aux338023.inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c x y z
    cases a <;> cases b <;> simp [G4aux338023.m, add_assoc]
  · intro a x
    cases a <;> simp [G4aux338023.m, G4aux338023.inv]
  · intro a b
    cases a
    · exact contDiff_fst.add contDiff_snd
    · exact contDiff_fst.add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp contDiff_snd)
  · intro a
    cases a
    · exact contDiff_id.neg
    · exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff).neg
  · intro v w
    unfold bracket
    rw [fld v, fld w]
    simp [VectorField.lieBracket]
  · rintro ⟨J, h1, h2, h3, h4⟩
    have e1 : J true 0 1 = Complex.I := by
      have := h4 false true 0 0 1
      rw [d2] at this
      simpa [G4aux338023.m, h1] using this.symm
    have e2 : J true 0 1 = -Complex.I := by
      have := h3 true false 0 0 1
      rw [d1] at this
      simpa [G4aux338023.m, h1] using this.symm
    have : Complex.I = -Complex.I := e1.symm.trans e2
    have h := congrArg Complex.im this
    simp at h
    norm_num at h
