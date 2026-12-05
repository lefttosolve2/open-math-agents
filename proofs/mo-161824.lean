import OMAStatements.S_mo_161824

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hadamard hn
  have hcard : 2 < Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using hn
  simpa only [Fintype.card_fin] using hadamard.four_dvd_card hcard
