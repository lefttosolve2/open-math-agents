import OMAStatements.S_mo_210237

open OMA.S_mo_210237

theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  refine ⟨fun α z step => ?_, fun α z step n => ?_⟩
  · have h1 : ∀ n : ℕ, ((stepPair step)^[n] (0, z)).1 = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', stepPair, ih]
    have h2 : ∀ n : ℕ, ((stepPair step)^[n + 1] (0, z)).2 =
        step n (((stepPair step)^[n] (0, z)).2) := by
      intro n
      rw [Function.iterate_succ_apply', stepPair, h1 n]
    refine ⟨rfl, h1, h2, ?_⟩
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [h2 n, ih]
  · induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]
