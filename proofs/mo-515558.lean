import OMAStatements.S_mo_515558

-- Problem: Where are all the reversible formal proofs systems?
-- Upstream: formal-conjectures statements/mo-515558.lean:0 (declaration OMA.S_mo_515558.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_515558.main := by
  open OMA.S_mo_515558 in
  intro S V a A p
  induction p with
  | refl t => simp [reverse, first, last]
  | step l r σ c b => cases b <;> simp [reverse, first, last, Valid]
  | chain p q hp hq =>
    obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨g1, g2, g3, g4⟩ := hq
    refine ⟨by simp [reverse, first, last, g1], by simp [reverse, first, last, h2], by simp [reverse, h3, g3], ?_⟩
    rintro ⟨vp, vq, e⟩
    exact ⟨g4 vq, h4 vp, by rw [g2, h1, e]⟩
