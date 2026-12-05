import OMAReductions.R_mo_324100_R1

-- Step mo-324100.R1.H1: hypothesis H1 of reduction mo-324100.R1
-- Credit: @markgoho
-- H1 := ∀ n h u v : ℕ, (n + h).choose h = u * v →     let s := (range h).filter (fun j => P (n + 1 + j) ^ 2 ≤ n + 1 + j)     (n + 1) ^ (h + s.card) ≤ (h.factorial * u) ^ 2 * (n + 1) ^ (Ω v)

theorem OMA.solution : OMA.R_mo_324100_R1.H1 := by
  exact OMA.R_mo_324100_R1.binomial_bound
