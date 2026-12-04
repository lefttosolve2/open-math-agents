import OMAStatements.S_mo_335417

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next
  let D : ℤ := ∑ i, (x i * y (next i) - y i * x (next i))
  change (∃ k : ℤ, |(D : ℚ)| / 2 = (k : ℚ) / 2) ∧ |(D : ℚ)| / 2 ≠ 1 / 3
  have hcast : |(D : ℚ)| = ((|D| : ℤ) : ℚ) := by exact_mod_cast (rfl : |D| = |D|)
  rw [hcast]
  refine ⟨⟨|D|, rfl⟩, ?_⟩
  intro h
  have hq : (3 : ℚ) * ((|D| : ℤ) : ℚ) = 2 := by linarith
  have hz : (3 : ℤ) * |D| = 2 := by exact_mod_cast hq
  omega
