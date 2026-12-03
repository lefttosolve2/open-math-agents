import OMAStatements.S_mo_217830

-- Problem: Possible Betti numbers of smooth complex varieties
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_217830.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 : A.det = (-A).det := by rw [← h, Matrix.det_transpose]
  rw [Matrix.det_neg, Fintype.card_fin, Odd.neg_one_pow ⟨k, rfl⟩] at h1
  linarith
