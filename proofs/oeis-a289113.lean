import OMAStatements.S_oeis_a289113
open OMA.S_oeis_a289113
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289113.main) := by
  rintro ⟨m, g, _, h⟩
  have H := h 3 (by decide)
  have i := Nat.nth_count (p := (W · = 0)) (show W 3 = 0 by decide +kernel)
  change Nat.nth _ 2 = _ at i
  simp [a, i] at H
  grind
