import OMAStatements.S_oeis_a262148

open OMA.S_oeis_a262148 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262148.main := by
  intro n
  have h : (n + 6) / 6 = n / 6 + 1 := by omega
  have hp : phase (n + 6) = phase n := Fin.ext (by change (n + 6) % 6 = n % 6; omega)
  simp only [terms, h, hp, block]
  rw [show 2 * (n / 6 + 1) + (if phase n = 0 ∨ phase n = 1 ∨ phase n = 4 then 1 else 2) =
      2 * (n / 6) + (if phase n = 0 ∨ phase n = 1 ∨ phase n = 4 then 1 else 2) + 2 by omega, pow_add]
  ring