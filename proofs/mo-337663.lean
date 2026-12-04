import OMAStatements.S_mo_337663

-- Proof against a statement another account has sent (pull request 157566); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337663.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y
    constructor
    · simp
    · have h : deriv (fun t : ℝ => -t) = fun _ => -1 := by
        funext z; simpa using (hasDerivAt_neg z).deriv
      rw [h]; norm_num
  · intro x y u v _ h
    linarith
