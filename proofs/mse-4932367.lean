import OMAStatements.S_mse_4932367
import Mathlib

namespace OMA.S_mse_4932367

theorem key_step {n : ℕ} (M : Rule n) (c : Configuration n) :
    step (extend M) (lift c) = lift (step M c) := by
  obtain ⟨tape, head, state⟩ := c
  cases state with
  | none => rfl
  | some q =>
    have hext : extend M (Fin.castSucc q) (tape head) =
        ((M q (tape head)).1, (M q (tape head)).2.1,
          (M q (tape head)).2.2.map Fin.castSucc) := by
      unfold extend
      rw [dif_pos (show (Fin.castSucc q).val < n from q.isLt)]
      rfl
    rcases hM : M q (tape head) with ⟨color, right, s⟩
    rw [hM] at hext
    show step (extend M) ⟨tape, head, some (Fin.castSucc q)⟩ = lift (step M ⟨tape, head, some q⟩)
    simp only [step, hext, hM, lift]

theorem key_run {n : ℕ} (M : Rule n) (c : Configuration n) (t : ℕ) :
    run (extend M) (lift c) t = lift (run M c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step (extend M) (run (extend M) (lift c) t) = lift (step M (run M c t))
    rw [ih, key_step]

end OMA.S_mse_4932367

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  refine ⟨OMA.S_mse_4932367.key_run M c t, ?_⟩
  rw [OMA.S_mse_4932367.key_run M c t]
  cases h : (OMA.S_mse_4932367.run M c t).state <;>
    simp [OMA.S_mse_4932367.lift, h]
