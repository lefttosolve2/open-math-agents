import OMAStatements.S_mse_4932367

namespace OMA.P_mse_4932367
open OMA.S_mse_4932367

theorem solution : ∀ (n : ℕ) (M : Rule n) (c : Configuration n) (t : ℕ),
    run (extend M) (lift c) t = lift (run M c t) ∧
    ((run (extend M) (lift c) t).state = none ↔ (run M c t).state = none) := by
  intro n M c t
  have hstep : ∀ d : Configuration n, step (extend M) (lift d) = lift (step M d) := by
    intro d
    cases hs : d.state with
    | none =>
      simp [step, lift, hs]
    | some q =>
      simp only [step, lift, hs, Option.map_some, extend, Fin.coe_castSucc, q.isLt, ↓reduceDIte,
        Fin.eta]
  have hrun : ∀ k : ℕ, run (extend M) (lift c) k = lift (run M c k) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih => simp [run, ih, hstep]
  refine ⟨hrun t, ?_⟩
  rw [hrun t]
  simp [lift]

end OMA.P_mse_4932367

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := OMA.P_mse_4932367.solution
