import OMAStatements.S_mo_108364

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := fun s hs => by
  induction s with
  | nil => simp
  | cons v r ih =>
    have := ih fun w hw => hs w (.tail _ hw)
    rcases hs v (.head _) with rfl | rfl | rfl | rfl <;> simp at this ⊢ <;> omega
