import OMAStatements.S_mse_4932367
import Mathlib

open OMA.S_mse_4932367

theorem OMA.step_4932367 {n : ℕ} (M : Rule n) (d : Configuration n) :
    step (extend M) (lift d) = lift (step M d) := by
  rcases d with ⟨tape, head, state⟩
  cases state with
  | none => rfl
  | some q =>
    rcases h : M q (tape head) with ⟨color, right, s⟩
    have hq : extend M (Fin.castSucc q) (tape head) = (color, right, s.map Fin.castSucc) := by
      simp [extend, h]
    simp only [step, lift, Option.map_some, hq]
    simp [h]

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  have key : run (extend M) (lift c) t = lift (run M c t) := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [run, ih, OMA.step_4932367]
  refine ⟨key, ?_⟩
  rw [key]
  simp [lift]
