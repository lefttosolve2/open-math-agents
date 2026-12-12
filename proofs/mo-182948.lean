import OMAStatements.S_mo_182948

/-!
# mo-182948: a two-valued sequence on `[0, n]` taking both values has a switch

If `f k = f (k + 1)` for all `k < n`, induction gives `f k = f 0` for all `k ≤ n`, so `f` could not take
both values on `[0, n]`.
-/

-- Problem: MathOverflow 182948
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f ⟨i, hi, hfi⟩ ⟨j, hj, hfj⟩
  by_contra hcon
  push Not at hcon
  have hconst : ∀ k, k ≤ n → f k = f 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← hcon k (by omega), ih (by omega)]
  have h1 := hconst i hi
  have h2 := hconst j hj
  rw [hfi] at h1
  rw [hfj, ← h1] at h2
  exact Bool.false_ne_true h2
