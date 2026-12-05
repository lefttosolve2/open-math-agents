import OMAStatements.S_mo_210237
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  refine ⟨?_, ?_⟩
  · intro α z step
    have h1 : ∀ n : ℕ, ((OMA.S_mo_210237.stepPair step)^[n] (0, z)).1 = n := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        show ((OMA.S_mo_210237.stepPair step)^[k] (0, z)).1 + 1 = k + 1
        rw [ih]
    have h3 : ∀ n : ℕ, ((OMA.S_mo_210237.stepPair step)^[n + 1] (0, z)).2 =
        step n (((OMA.S_mo_210237.stepPair step)^[n] (0, z)).2) := by
      intro n
      rw [Function.iterate_succ_apply']
      show step ((OMA.S_mo_210237.stepPair step)^[n] (0, z)).1 _ = _
      rw [h1 n]
    refine ⟨rfl, h1, h3, ?_⟩
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [h3 k, ih]
  · intro α z step n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
