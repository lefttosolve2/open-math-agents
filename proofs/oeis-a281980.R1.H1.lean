import OMAReductions.R_oeis_a281980_R1
-- Step oeis-a281980.R1.H1: hypothesis H1 of reduction oeis-a281980.R1
-- Credit: another contributor

/-!
A finite check: for each `n ≤ 250` a term `t = x^4 + y^2` (`x < 4`, `y < 16`, `x^2 + 24y` a
square) and `a < 16` work with `b = √(n - t - a^2)`; the bounded statement is decided by the kernel.
-/

theorem OMA.solution : OMA.R_oeis_a281980_R1.H1 := by
  have : ∀ n < 251, ∃ x < 4, ∃ y < 16, IsSquare (x ^ 2 + 24 * y) ∧ ∃ a < 16,
      x ^ 4 + y ^ 2 + a ^ 2 ≤ n ∧ (n - x ^ 4 - y ^ 2 - a ^ 2).sqrt ^ 2 = n - x ^ 4 - y ^ 2 - a ^ 2 := by
    decide +kernel
  intro n hn
  obtain ⟨x, -, y, -, h, a, -, hl, hb⟩ := this n (by omega)
  exact ⟨a, (n - x ^ 4 - y ^ 2 - a ^ 2).sqrt, _, ⟨x, y, rfl, h⟩, by omega⟩
