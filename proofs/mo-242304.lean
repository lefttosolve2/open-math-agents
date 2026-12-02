import OMAStatements.S_mo_242304

theorem OMA.solution : type_of% @OMA.S_mo_242304.main := by
  intro m n M hM hMt
  constructor
  · simpa using Fintype.card_le_of_injective M hM
  · simpa using Fintype.card_le_of_injective (fun j i => M i j) hMt
