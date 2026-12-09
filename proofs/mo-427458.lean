import OMAStatements.S_mo_427458
import Mathlib

open OMA.S_mo_427458

theorem OMA.solution : type_of% @OMA.S_mo_427458.main := by
  classical
  refine ⟨fun e => ?_⟩
  let v0 : smallCompletion := ⟨fun n _ => 0, fun n => rfl, fun n => rfl⟩
  let v1 : smallCompletion :=
    ⟨fun n w => if ∃ i, w i = 1 then 1 else 0, fun n => by
      simp [action], fun n => by
      funext w
      simp [transition, Fin.exists_fin_succ']⟩
  have hsub : ∀ a b : largeCompletion, a = b := fun a b =>
    Subtype.ext (funext fun n => by rw [a.2.1 n, b.2.1 n])
  have h01 : v0 = v1 := e.injective (hsub _ _)
  have := congrArg (fun v : smallCompletion => v.1 1 (fun _ => 1)) h01
  simp [v0, v1] at this
