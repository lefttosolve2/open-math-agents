import OMAStatements.S_mo_381308

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  have h (n : ℕ) : ⌊(n : ℝ) + Real.sqrt n⌋₊ = n + ⌊Real.sqrt n⌋₊ := by
    rw [add_comm, Nat.floor_add_natCast (Real.sqrt_nonneg _) n, add_comm]
  intro i j hij
  change ⌊(i : ℝ) + Real.sqrt i⌋₊ < ⌊(j : ℝ) + Real.sqrt j⌋₊
  rw [h, h]
  have hs : Real.sqrt (i : ℝ) ≤ Real.sqrt (j : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hij.le)
  have hf := Nat.floor_mono hs
  omega