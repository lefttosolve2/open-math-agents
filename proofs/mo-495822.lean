import OMAStatements.S_mo_495822
import Mathlib
open OMA.S_mo_495822
theorem OMA.solution : type_of% @OMA.S_mo_495822.main := by
  intro M N _ _ f g K h
  let D : C(Torus f, ℝ) := {
    toFun := Quot.lift (fun x => (K x).2 - x.2) (by
      rintro x _ rfl
      rw [h]
      change _ = ((K x).2 + 1) - (x.2 + 1)
      ring)
    continuous_toFun := continuous_quot_lift _ (by fun_prop) }
  refine ⟨{ toFun := fun z => height f z.2 + (((1 - (z.1 : ℝ)) * D z.2 : ℝ) : AddCircle (1 : ℝ))
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro q
    induction q using Quot.inductionOn with
    | h x =>
      change (x.2 : AddCircle (1 : ℝ)) + (((1 - 0) * ((K x).2 - x.2) : ℝ) : AddCircle (1 : ℝ)) = ((K x).2 : AddCircle (1 : ℝ))
      simp
  · intro q
    simp
