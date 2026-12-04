import OMAStatements.S_mo_432995

-- Proof against a statement another account has sent (pull request 146251); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432995.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  refine ⟨fun x y h hne => ?_, by norm_num⟩
  obtain ⟨k, hk⟩ := h
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rw [hx, hy] <;> omega
