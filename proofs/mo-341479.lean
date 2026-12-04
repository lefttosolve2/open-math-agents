import OMAStatements.S_mo_341479
import Mathlib
open OMA.S_mo_341479
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341479.main) := by
  intro H
  let p : R := ⟨fun x => max x 0, by fun_prop⟩
  let m : R := ⟨fun x => max (-x) 0, by fun_prop⟩
  obtain ⟨_ | n, q, hq, U⟩ := H (.of fun _ _ => p)
  · obtain ⟨h, hh, -⟩ := U 1 (.of fun _ _ => m) (by ext i j x; rcases le_total x 0 with h | h <;> simp [Matrix.mul_apply, p, m, h])
    simpa [Matrix.mul_apply, m] using congrArg (fun A : Hom 1 1 => A 0 0 (-1)) hh
  · obtain ⟨u, -, hu⟩ := U (n+1) 0 (by simp)
    have := congrArg (fun A : Hom _ _ => A 0 0 1) ((hu (p • 1) ?_).trans (hu 0 (by simp)).symm)
    · simp [p] at this
    · show _ = _; rw [Matrix.smul_mul, Matrix.one_mul]
      funext i j
      fin_cases j
      simpa [mul_comm, Matrix.mul_apply] using congrFun (congrFun hq i) 0
