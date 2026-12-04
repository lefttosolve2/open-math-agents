import OMAStatements.S_mo_105854

-- Proof against a statement another account has sent (pull request 135415); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105854.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_105854.main := by
  intro G _
  exact card_comm_eq_card_conjClasses_mul_card G
