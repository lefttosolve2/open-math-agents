import OMAStatements.S_mo_436283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436283.main := by
  intro D _
  refine ⟨fun _ => 0, fun _ => Matrix.of (fun i j => if i = 1 ∧ j = 1 then 1 else 0), fun p i j => rfl,
    fun p i j => ?_, fun p h => ?_, ?_, ?_⟩
  · simp only [Matrix.of_apply]
    by_cases h1 : i = 1 <;> by_cases h2 : j = 1 <;> simp [h1, h2]
  · have := congrFun (congrFun h 1) 1
    simp at this
  · funext i
    simp [OMA.S_mo_436283.forceResultant, OMA.S_mo_436283.traction]
  · funext i
    fin_cases i <;> simp [OMA.S_mo_436283.momentResultant, OMA.S_mo_436283.moment, OMA.S_mo_436283.traction]
