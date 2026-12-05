import OMAStatements.S_oeis_a254835

open OMA.S_oeis_a254835

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a254835.main) := by
  intro h
  have h23 := h.1 23 (by decide)
  have hactual : nonagons 23 = 187 := by decide
  have hpredicted : 2 * nonagons 22 - 2 * nonagons 21 +
      2 * nonagons 20 - nonagons 19 = 189 := by decide
  change nonagons 23 = 2 * nonagons 22 - 2 * nonagons 21 +
      2 * nonagons 20 - nonagons 19 at h23
  omega
