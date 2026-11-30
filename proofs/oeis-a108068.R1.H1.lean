import OMAReductions.R_oeis_a108068_R1

-- Step oeis-a108068.R1.H1: the value 6 occurs in A108068.
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Witness n = 720 = 6! = 3! * 5!: the pairs (0,6), (1,6), (6,0), (6,1), (3,5), (5,3).
-- Any pair with i! * j! = 720 has i, j < 7 (7! = 5040 > 720), so the count reduces to a
-- finite check over range 7 x range 7.

lemma oeis_a108068_lt7 {i j : ℕ} (h : i.factorial * j.factorial = 720) : i < 7 := by
  by_contra hc
  have h1 : (7 : ℕ).factorial ≤ i.factorial := Nat.factorial_le (by omega)
  have h2 : i.factorial ≤ i.factorial * j.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
  have h3 : (7 : ℕ).factorial = 5040 := rfl
  omega

theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  refine ⟨720, ?_⟩
  have key : (Finset.range (720 + 1) ×ˢ Finset.range (720 + 1)).filter
      (fun p : ℕ × ℕ => p.1.factorial * p.2.factorial = 720) =
      (Finset.range 7 ×ˢ Finset.range 7).filter
      (fun p : ℕ × ℕ => p.1.factorial * p.2.factorial = 720) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨⟨oeis_a108068_lt7 h, oeis_a108068_lt7 (by rw [mul_comm]; exact h)⟩, h⟩
    · rintro ⟨⟨hi, hj⟩, h⟩
      exact ⟨⟨by omega, by omega⟩, h⟩
  show ((Finset.range (720 + 1) ×ˢ Finset.range (720 + 1)).filter
      (fun p : ℕ × ℕ => p.1.factorial * p.2.factorial = 720)).card = 6
  rw [key]
  decide
