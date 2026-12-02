import OMAReductions.R_oeis_a283273_R1

-- Step oeis-a283273.R1.H1: hypothesis H1 of reduction oeis-a283273.R1
-- Credit: @ChinesePrince07
-- H1 := ∀ n : ℕ, n ≤ 300 → n % 4 ≠ 0 → n % 8 ≠ 7 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2
-- Proof: case split on n; an explicit (x, y, z, t) for every admissible n up to 300.

theorem OMA.solution : OMA.R_oeis_a283273_R1.H1 := by
  intro n hn h4 h8
  interval_cases n
  · exact (h4 (by decide)).elim
  · exact ⟨0, 1, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-1, 1, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-1, 1, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-2, 1, 0, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨1, 2, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨2, 2, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, -1, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-3, 1, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-3, 2, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-3, 2, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨1, 4, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, 3, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, -3, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-2, 4, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-3, 3, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-4, 3, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-1, 5, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-5, 1, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-2, 5, 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨-5, 2, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨2, 5, 2, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨-5, 3, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-5, 3, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨6, 1, 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨1, 6, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-6, 2, 1, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-4, 5, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-3, 5, 3, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-6, 3, 0, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨3, 6, 1, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨6, 3, 2, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨7, 1, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-5, 5, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨2, 7, 0, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨-7, 2, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-2, 7, 2, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨7, -3, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-7, 3, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-6, 5, 0, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨2, 7, 3, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-7, 4, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-7, 4, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨-7, 3, 3, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-8, 1, 2, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨-5, 6, 3, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨8, -3, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-5, 7, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨7, -5, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-8, 3, 2, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨-7, 5, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨0, 9, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨0, -1, 9, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-5, 7, 3, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-6, 7, 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨-7, 6, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-8, 5, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨8, -5, 1, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-9, 3, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-8, 5, 2, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨9, -3, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨9, -4, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-9, 4, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-7, 5, 5, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨10, -1, 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨-7, 2, 7, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨2, 10, 1, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-9, 5, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-9, 5, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨10, 3, 0, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨9, 5, 2, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-7, 8, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-8, 7, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨5, 9, 3, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-10, 4, 1, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨9, -6, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-9, 6, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨11, -1, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨11, 1, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-10, 5, 0, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨-5, 10, 1, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-8, 7, 4, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨3, 11, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-9, 7, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨6, 9, 4, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact ⟨-11, 3, 2, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-4, 11, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨-11, 4, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨-11, 3, 3, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨4, 11, 2, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨-9, 6, 5, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨1, 12, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨11, -5, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-11, 5, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-10, 7, 0, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨-7, 10, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨12, 3, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨12, -3, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-11, 5, 3, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-11, 6, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-11, 6, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-12, 1, 4, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-9, 9, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-9, -1, 9, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-10, 8, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-6, 11, 3, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨12, -5, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-1, 13, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-7, 11, 1, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨13, -2, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-11, 7, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-8, -7, 8, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-12, 3, 5, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, 13, 1, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-10, 9, 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨9, 10, 1, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨13, 0, 4, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-11, 8, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨-13, 3, 3, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-13, 4, 2, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨10, -9, 3, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-12, 7, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨12, -7, 1, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-13, 5, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨14, 1, 0, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨1, 14, 1, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨14, -1, 2, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨3, -12, 7, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨-9, 11, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-3, 14, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-13, 6, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-13, 2, 6, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-13, 5, 4, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-11, 9, 3, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨14, 4, 1, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-14, 3, 3, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-8, 12, 3, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-13, 7, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-13, 7, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-11, 10, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨5, 14, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-14, 5, 2, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨-12, 9, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-1, 15, 1, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨2, 15, 0, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨-11, 10, 3, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-8, 13, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨15, -3, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, 15, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-13, 8, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-11, 9, 6, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-12, 9, 4, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨15, -1, 4, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨11, 11, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-14, 7, 0, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨-14, 1, 7, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨13, -8, 4, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-5, 15, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨-13, 9, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨12, -10, 3, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-15, 5, 2, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨16, 1, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨1, 16, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact ⟨-15, 5, 3, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨6, 15, 0, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact ⟨-15, 6, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨15, -6, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-11, 12, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨11, -11, 5, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-10, 13, 0, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨13, 10, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-2, -13, 10, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨15, -7, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-15, 7, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-14, 9, 0, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨-13, 10, 3, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-9, 14, 2, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨16, -5, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-15, 7, 3, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-16, 5, 2, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨15, -6, 5, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-15, 8, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨-13, 11, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨-11, 13, 1, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
  · exact ⟨-2, 17, 0, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨17, -2, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact (h8 (by decide)).elim
  · exact (h4 (by decide)).elim
  · exact ⟨-14, 10, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨15, -8, 3, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨-13, 11, 3, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact (h4 (by decide)).elim
