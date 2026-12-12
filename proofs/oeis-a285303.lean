import OMAStatements.S_oeis_a285303
open OMA.S_oeis_a285303
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285303.main) := by
  rintro ⟨m, g, _, h⟩
  have H := h 1 (by decide)
  have i := Nat.nth_count (p := (W · = 1)) (show W 2 = 1 by decide +kernel)
  change Nat.nth _ 0 = _ at i
  simp [a, i] at H
  grind
