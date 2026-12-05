import OMAStatements.S_mo_429693
import Mathlib

/-!
Take the nilpotent matrix `A = !![0, 1; 0, 0]`. Then `act A f = (f 0 + D (f 1), f 1)`, whose inverse is
`g ↦ (g 0 - D (g 1), g 1)`; both maps are continuous linear, built with `ContinuousLinearMap.pi`.
-/

open OMA.S_mo_429693 in
theorem OMA.solution : type_of% @OMA.S_mo_429693.main := by
  refine ⟨!![0, 1; 0, 0], ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℝ) = 0 := congrFun (congrFun h 0) 1
    exact one_ne_zero h1
  · rw [Matrix.det_fin_two_of]
    ring
  · let p : Fin 2 → (V →L[ℝ] S) := fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => S) i
    let T : V →L[ℝ] V := ContinuousLinearMap.pi ![p 0 + D.comp (p 1), p 1]
    let U : V →L[ℝ] V := ContinuousLinearMap.pi ![p 0 - D.comp (p 1), p 1]
    have hUT : Function.LeftInverse U T := by
      intro f
      funext i
      fin_cases i
      · show (f 0 + D (f 1)) - D (f 1) = f 0
        exact add_sub_cancel_right _ _
      · rfl
    have hTU : Function.RightInverse U T := by
      intro g
      funext i
      fin_cases i
      · show (g 0 - D (g 1)) + D (g 1) = g 0
        exact sub_add_cancel _ _
      · rfl
    refine ⟨ContinuousLinearEquiv.equivOfInverse T U hUT hTU, ?_⟩
    intro f
    funext i
    fin_cases i
    · show T f 0 = f 0 + ∑ j, (!![0, 1; 0, 0] : Mat) 0 j • D (f j)
      rw [Fin.sum_univ_two]
      show T f 0 = f 0 + ((0 : ℝ) • D (f 0) + (1 : ℝ) • D (f 1))
      rw [zero_smul, one_smul, zero_add]
      rfl
    · show T f 1 = f 1 + ∑ j, (!![0, 1; 0, 0] : Mat) 1 j • D (f j)
      rw [Fin.sum_univ_two]
      show T f 1 = f 1 + ((0 : ℝ) • D (f 0) + (0 : ℝ) • D (f 1))
      rw [zero_smul, zero_smul, add_zero, add_zero]
      rfl
