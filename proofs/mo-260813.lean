import OMAStatements.S_mo_260813

-- Linear arithmetic over ℤ (omega): 245 · 708 ≡ 1, so 245 m mod 1213 ≤ 4 pins m down to five
-- residues, none of which gives 1188 m mod 1213 ≤ 4 except m ≡ 0
-- (the next comment explains why: the relation 22 · 245 - 27 · 1188 ≡ 0 (mod 1213) forces the point far from the corner).

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, h1, h2, h3, h4⟩
  have : 245 * m % 1213 = 0 ∨ 245 * m % 1213 = 1 ∨ 245 * m % 1213 = 2 ∨ 245 * m % 1213 = 3 ∨
      245 * m % 1213 = 4 := by omega
  rcases this with h | h | h | h | h <;> omega
