import OMAStatements.S_mo_258975
import Mathlib
open OMA.S_mo_258975
private lemma hd (p u : E) : fderiv ℝ (fun q : E => q.1) p u = u.1 := by
  have h : fderiv ℝ (Prod.fst : E → ℝ) p = ContinuousLinearMap.fst ℝ ℝ ℝ := hasFDerivAt_fst.fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) h
private lemma he (p u : E) : fderiv ℝ (fun q : E => q.2) p u = u.2 := by
  have h : fderiv ℝ (Prod.snd : E → ℝ) p = ContinuousLinearMap.snd ℝ ℝ ℝ := hasFDerivAt_snd.fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) h
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258975.main) := by
  rintro ⟨C, hc, ht⟩
  have h : cohom 2 1 := by
    refine ⟨fun _ => 0, fun q => q.1, contDiff_const, contDiff_fst, ?_⟩
    intro p u v
    simp [area, hd] <;> ring
  obtain ⟨T,t⟩ := ht 2 1 (by norm_num) (by norm_num) h
  let x : A := ⟨Prod.fst, contDiff_fst⟩
  let y : A := ⟨Prod.snd, contDiff_snd⟩
  have a := t x y 0
  have b := t y x 0
  have comm : prod y x = prod x y := Subtype.ext (funext fun p => mul_comm (y.1 p) (x.1 p))
  rw [comm] at b
  have e := hc 2 (by norm_num) x y 0
  have f := hc 1 (by norm_num) x y 0
  have k (c : ℝ) : poisson c x y 0 = 1/c := by simp [poisson,x,y,hd,he]
  rw [k] at e f
  linarith [a,b]
