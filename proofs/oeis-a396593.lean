import OMAStatements.S_oeis_a396593

open OMA.S_oeis_a396593 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396593.main := fun hG =>
  ⟨fun k hk => by have := hG (k + 1) (by omega); simp [diff, hG k hk] at this; omega,
   fun k n => by rintro (h | h) (g | g) <;> simp [diff, *]⟩
