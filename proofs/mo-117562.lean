import OMAStatements.S_mo_117562

namespace OMA.S_mo_117562

instance instDecidableAdj (n : ℕ) (s t : Equiv.Perm (Fin n)) : Decidable (Adj n s t) := by
  unfold Adj
  infer_instance

end OMA.S_mo_117562

theorem OMA.solution : type_of% @OMA.S_mo_117562.main := by
  constructor
  · constructor
    · rw [Fintype.card_perm, Fintype.card_fin]
      decide +kernel
    · decide +kernel
  · constructor
    · decide +kernel
    · constructor
      · decide +kernel
      · decide +kernel
