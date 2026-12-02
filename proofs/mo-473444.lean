import OMAStatements.S_mo_473444

theorem OMA.solution : type_of% @OMA.S_mo_473444.main := by
  intro f hf hb z w
  obtain ⟨c, hc⟩ := hf.exists_const_forall_eq_of_bounded hb
  exact (hc z).trans (hc w).symm
