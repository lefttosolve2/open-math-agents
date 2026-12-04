import OMAReductions.R_oeis_a338096_R1
-- Step oeis-a338096.R1.H1: hypothesis H1 of reduction oeis-a338096.R1

/-!
A finite check: for each `n ≤ 200` some `k < 7`, `y < 18`, `z < 20` work with
`x = 2^k - 2y - 3z` and `w = √(2n + 1 - x² - y² - z²)`; the bounded statement is decided by the
kernel.
-/

theorem OMA.solution : OMA.R_oeis_a338096_R1.H1 := by
  have : ∀ n < 201, ∃ k < 7, ∃ y < 18, ∃ z < 20, 1 ≤ k ∧ 2 * y + 3 * z ≤ 2 ^ k ∧
      (2 ^ k - 2 * y - 3 * z) ^ 2 + y ^ 2 + z ^ 2 ≤ 2 * n + 1 ∧
      (2 * n + 1 - (2 ^ k - 2 * y - 3 * z) ^ 2 - y ^ 2 - z ^ 2).sqrt ^ 2 =
        2 * n + 1 - (2 ^ k - 2 * y - 3 * z) ^ 2 - y ^ 2 - z ^ 2 := by
    decide +kernel
  intro n hn
  obtain ⟨k, -, y, -, z, -, hk, h, hl, e⟩ := this n (by omega)
  exact ⟨2 ^ k - 2 * y - 3 * z, y, z, (2 * n + 1 - (2 ^ k - 2 * y - 3 * z) ^ 2 - y ^ 2 - z ^ 2).sqrt, k, hk,
    by omega, by omega⟩
