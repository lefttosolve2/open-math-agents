import OMAStatements.S_mo_210237
import Mathlib

/-!
Unfold one step of the iteration at a time: the first coordinate counts the steps, so the second
coordinate is updated with `step n` at step `n`, which is the recursion defining `Nat.rec`. The
last claim is the same induction for a step function that ignores the counter.
-/

theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  refine ⟨fun α z step => ?_, fun α z step n => ?_⟩
  · have h1 : ∀ n : ℕ, ((OMA.S_mo_210237.stepPair step)^[n] (0, z)).1 = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact congrArg (· + 1) ih
    have h2 : ∀ n : ℕ, ((OMA.S_mo_210237.stepPair step)^[n + 1] (0, z)).2
        = step n (((OMA.S_mo_210237.stepPair step)^[n] (0, z)).2) := by
      intro n
      rw [Function.iterate_succ_apply']
      exact congrArg (fun k => step k ((OMA.S_mo_210237.stepPair step)^[n] (0, z)).2) (h1 n)
    refine ⟨rfl, h1, h2, ?_⟩
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (h2 n).trans (congrArg (step n) ih)
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg step ih
