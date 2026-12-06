import OMAStatements.S_mo_436283
import Mathlib

/-!
# Proof of mo-436283: Non-injectivity of beam force and moment resultants

Taking `s = 0` and `t` constantly equal to the symmetric matrix `diag(0, 1, 0)`, both stress
fields are symmetric and everywhere distinct, yet have identically zero first column (traction),
so both force and moment resultants vanish identically.
-/

namespace OMA.P_mo_436283

open OMA.S_mo_436283

private def tMat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 0]

theorem main_proof : type_of% @OMA.S_mo_436283.main := by
  intro D _
  refine ⟨fun _ => 0, fun _ => tMat, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ i j
    rfl
  · intro _ i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro p h
    have h11 := congrFun (congrFun h 1) 1
    simp [tMat] at h11
  · have htr : ∀ p : ℝ × ℝ, traction (fun _ => tMat) p = traction (fun _ => 0) p := fun p => by
      ext i
      fin_cases i <;> rfl
    ext i
    simp [forceResultant, htr]
  · have htr : ∀ p : ℝ × ℝ, traction (fun _ => tMat) p = traction (fun _ => 0) p := fun p => by
      ext i
      fin_cases i <;> rfl
    ext i
    simp [momentResultant, moment, htr]

end OMA.P_mo_436283

theorem OMA.solution : type_of% @OMA.S_mo_436283.main := OMA.P_mo_436283.main_proof
