import OMAStatements.S_mo_151747

-- Problem: mo-151747
-- Upstream: formal-conjectures statements/mo-151747.lean (declaration OMA.S_mo_151747.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Substitute b = c + 3/2, expand both truncated sums (3 and 5 terms), clear the denominators c, c+1, c+2, c+3, ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, b = c + 3 / 2 := ⟨b - 3 / 2, by ring⟩
  simp only [add_sub_cancel_right]
  intro h0 h1 h2 h3
  simp [OMA.S_mo_151747.trunc, OMA.S_mo_151747.rising, Finset.sum_range_succ, Finset.prod_range_succ,
    Nat.factorial]
  field_simp
  ring
