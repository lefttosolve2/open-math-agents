import OMAStatements.S_mo_480436
import Mathlib

open OMA.S_mo_480436

theorem OMA.solution : type_of% @OMA.S_mo_480436.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p v
    ext i
    fin_cases i <;> simp [J4] <;> ring
  · intro hInt
    let e0 : Vec 4 := ![1, 0, 0, 0]
    let e2 : Vec 4 := ![0, 0, 1, 0]
    let X : Vec 4 → Vec 4 := fun _ => e0
    let Y : Vec 4 → Vec 4 := fun _ => e2
    let P : Vec 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let c : Vec 4 := ![0, 0, 0, 1]
    let B : Vec 4 → Vec 4 := fun q => ![q 0, 0, 0, 1]
    have hP : HasFDerivAt (fun q : Vec 4 => P q) P 0 := P.hasFDerivAt
    have hBraw : HasFDerivAt (fun q : Vec 4 => P q • e0 + c)
        (P.smulRight e0) 0 := by
      exact (hP.smul_const e0).add_const c
    have hfunB : (fun q : Vec 4 => P q • e0 + c) = B := by
      funext q
      ext i
      fin_cases i <;> simp [P, e0, c, B]
    have hB : HasFDerivAt B (P.smulRight e0) 0 := by
      rw [hfunB] at hBraw
      exact hBraw
    have hBder : fderiv ℝ B 0 = P.smulRight e0 := hB.fderiv
    have hA : (fun q : Vec 4 => J4 q (X q)) = fun _ => ![0, 1, 0, 0] := by
      funext q
      ext i
      fin_cases i <;> simp [J4, X, e0]
    have hBfun : (fun q : Vec 4 => J4 q (Y q)) = B := by
      funext q
      ext i
      fin_cases i <;> simp [J4, Y, e2, B]
    have hN : nijenhuis J4 X Y 0 = ![0, -1, 0, 0] := by
      simp only [nijenhuis, lieBracket, hA, hBfun, hBder]
      ext i
      fin_cases i <;> simp [X, Y, J4, P, e0, e2, B]
    have hz := hInt X Y 0
    rw [hN] at hz
    have hc := congrArg (fun v : Vec 4 => v 1) hz
    norm_num at hc
  · intro p _ v hv
    constructor
    · simp [J4, hv.2]
    · simp [J4, hv.1]
  · intro p _ v hv
    ext i
    fin_cases i <;> simp [J4, hv.1, hv.2]
  · intro X Y p
    let e0 : Vec 2 := ![1, 0]
    let e1 : Vec 2 := ![0, 1]
    let L : Vec 2 →L[ℝ] Vec 2 :=
      -((ContinuousLinearMap.proj (1 : Fin 2)).smulRight e0) +
        ((ContinuousLinearMap.proj (0 : Fin 2)).smulRight e1)
    have hJ : ∀ q v : Vec 2, J2 q v = L v := by
      intro q v
      ext i
      fin_cases i <;> simp [J2, L, e0, e1]
    have hL2 : ∀ v : Vec 2, L (L v) = -v := by
      intro v
      ext i
      fin_cases i <;> simp [L, e0, e1]
    have hderiv : ∀ (F : Vec 2 → Vec 2) (v : Vec 2),
        fderiv ℝ (fun q => J2 q (F q)) p v = L (fderiv ℝ F p v) := by
      intro F v
      have hfun : (fun q => J2 q (F q)) = fun q => L (F q) := by
        funext q
        exact hJ q (F q)
      rw [hfun]
      by_cases hF : DifferentiableAt ℝ F p
      · have h' : HasFDerivAt (fun q => L (F q))
            (L.comp (fderiv ℝ F p)) p := by
          simpa only [Function.comp_def] using L.hasFDerivAt.comp p hF.hasFDerivAt
        rw [h'.fderiv]
        rfl
      · have hcomp : ¬ DifferentiableAt ℝ (fun q => L (F q)) p := by
          intro h
          apply hF
          have hh : DifferentiableAt ℝ (fun q => (-L) (L (F q))) p := by
            simpa only [Function.comp_def] using (-L).differentiableAt.comp p h
          have hfun2 : (fun q : Vec 2 => (-L) (L (F q))) = F := by
            funext q
            have hq := hL2 (F q)
            calc
              (-L) (L (F q)) = - (L (L (F q))) := by simp
              _ = - (-(F q)) := by rw [hq]
              _ = F q := by simp
          rw [hfun2] at hh
          exact hh
        rw [fderiv_zero_of_not_differentiableAt hF,
          fderiv_zero_of_not_differentiableAt hcomp]
        simp
    simp only [nijenhuis, lieBracket, hderiv]
    simp only [hJ, map_sub, hL2]
    abel
