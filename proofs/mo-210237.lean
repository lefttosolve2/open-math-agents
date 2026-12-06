import OMAStatements.S_mo_210237
import Mathlib

/-!
# Proof for MO 210237: Coexistence and interdefinability of iteration and primitive recursion

Proves the four identities for `stepPair step` and the reduction of `Nat.rec` with a
constant-step function to `Function.iterate`.
-/

/-- Proof of `OMA.S_mo_210237.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  refine ⟨?_, ?_⟩
  · intro α z step
    have h1 : ∀ n : ℕ, ((OMA.S_mo_210237.stepPair step)^[n] (0, z)).1 = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        simpa [OMA.S_mo_210237.stepPair] using ih
    have h2 : ∀ n : ℕ,
        ((OMA.S_mo_210237.stepPair step)^[n + 1] (0, z)).2 =
          step n (((OMA.S_mo_210237.stepPair step)^[n] (0, z)).2) := by
      intro n
      rw [Function.iterate_succ_apply']
      change step (((OMA.S_mo_210237.stepPair step)^[n] (0, z)).1)
        (((OMA.S_mo_210237.stepPair step)^[n] (0, z)).2) = _
      rw [h1 n]
    have h3 : ∀ n : ℕ,
        ((OMA.S_mo_210237.stepPair step)^[n] (0, z)).2 = Nat.rec z step n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [h2 n, ih]
    exact ⟨rfl, h1, h2, h3⟩
  · intro α z step n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg step ih
