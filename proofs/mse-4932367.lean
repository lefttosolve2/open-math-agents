import OMAStatements.S_mse_4932367

-- Credit: @dogaozden

namespace OMA.Aux4932367
open OMA.S_mse_4932367

theorem step_lift {n : ℕ} (M : Rule n) (c : Configuration n) :
    step (extend M) (lift c) = lift (step M c) := by
  rcases c with ⟨tape, head, _ | q⟩
  · rfl
  · have hq : (Fin.castSucc q).val < n := by simp
    rcases hres : M q (tape head) with ⟨col, r, s⟩
    have he : extend M (Fin.castSucc q) (tape head) = (col, r, s.map Fin.castSucc) := by
      simp only [extend, dif_pos hq]
      have : (⟨(Fin.castSucc q).val, hq⟩ : Fin n) = q := Fin.ext (by simp)
      rw [this, hres]
    simp only [step, lift, Option.map_some]
    simp only [he, hres]

theorem run_lift {n : ℕ} (M : Rule n) (c : Configuration n) (t : ℕ) :
    run (extend M) (lift c) t = lift (run M c t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, ih, step_lift]

end OMA.Aux4932367

open OMA.S_mse_4932367 OMA.Aux4932367 in
theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  refine ⟨run_lift M c t, ?_⟩
  rw [run_lift]
  simp [lift]
