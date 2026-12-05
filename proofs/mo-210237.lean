import OMAStatements.S_mo_210237

open Function OMA.S_mo_210237

theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  constructor
  · intro α z step
    have h (n : ℕ) : (stepPair step)^[n] (0, z) = (n, Nat.rec z step n) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
    exact ⟨rfl, fun n => congrArg Prod.fst (h n), by intro n; rw [h, h],
      fun n => congrArg Prod.snd (h n)⟩
  · intro α z step n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact congrArg step ih
