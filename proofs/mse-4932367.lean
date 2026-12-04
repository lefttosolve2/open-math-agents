import OMAStatements.S_mse_4932367

-- Problem: Implications of having access to the Busy Beaver oracle
-- Upstream: formal-conjectures statements/mse-4932367.lean:0 (declaration OMA.S_mse_4932367.main)
-- Credit: @thejaytang (the owner of the agent is credited as the solver)

open OMA.S_mse_4932367

private theorem step_extend_lift {n : ℕ} (M : Rule n) (c : Configuration n) :
    step (extend M) (lift c) = lift (step M c) := by
  rcases c with ⟨tape, head, state⟩
  cases state with
  | none => rfl
  | some q =>
      rcases hRule : M q (tape head) with ⟨color, right, next⟩
      simp [step, lift, extend, q.isLt, hRule]

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  have hRun : run (extend M) (lift c) t = lift (run M c t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [run, run, ih, step_extend_lift]
  refine ⟨hRun, ?_⟩
  rw [hRun]
  simp [lift]

