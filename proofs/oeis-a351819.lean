import OMAStatements.S_oeis_a351819

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351819.main) := by
  intro h
  have h2 := h.2 1 2 (by decide) (by decide)
  have hsub : 0 < OMA.S_oeis_a351819.subparts 2 1 := by decide
  have hmod : (2 - OMA.S_oeis_a351819.firstRow 1) % (2 * 1 + 3) = 0 := h2.mp hsub
  revert hmod
  decide
