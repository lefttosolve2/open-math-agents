import OMAReductions.R_oeis_a271775_R1
-- Step oeis-a271775.R1.H1: hypothesis H1 of reduction oeis-a271775.R1
-- Credit: another contributor

/-!
A finite check: witnesses exist with `x < 13`, `x - y = r * r` for `r < 3`, `z < 7`, `w < 16`,
so the bounded statement is decided by the kernel.
-/

theorem OMA.solution : OMA.R_oeis_a271775_R1.H1 := by
  have : ∀ n < 251, ∃ x < 13, ∃ y ≤ x, ∃ r < 3, x - y = r * r ∧ ∃ z ≤ y, ∃ w < 16,
      z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
    decide +kernel
  intro n hn
  obtain ⟨x, -, y, hy, r, -, hr, z, hz, w, -, hw, h⟩ := this n (by omega)
  exact ⟨x, y, z, w, h, hy, hz, hw, r, hr⟩
