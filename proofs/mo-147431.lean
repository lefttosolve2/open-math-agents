import OMAStatements.S_mo_147431

/-!
# mo-147431: geometric progressions hitting `Q` infinitely often

Take `k ∈ Q`, `α = k` and `β = 1`; then `α βⁿ = k` for every `n`, so `ns = {1, …, N + 1}` works.
-/

-- Problem: MathOverflow 147431
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  intro Q ⟨k, hk⟩ N
  refine ⟨k, 1, Finset.Icc 1 (N + 1), by simp, fun n hn => ⟨?_, k, hk, by simp⟩⟩
  exact (Finset.mem_Icc.mp hn).1
