import OMAStatements.S_mo_335417

/-!
# Proof of OMA.S_mo_335417.main

The shoelace sum `D` of integer coordinates is an integer, so `|(D : ℚ)| / 2` equals the
half-integer `(|D| : ℚ) / 2`, which cannot equal `1 / 3` since `3 * |D| = 2` has no integer
solution.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next D
  refine ⟨⟨|D|, by simp⟩, ?_⟩
  intro h
  have hcast : (|(D : ℚ)| : ℚ) = ((|D| : ℤ) : ℚ) := by simp
  rw [hcast] at h
  have hrat : (3 * (|D| : ℤ) : ℚ) = 2 := by linarith
  have hint : (3 : ℤ) * |D| = 2 := by exact_mod_cast hrat
  omega
