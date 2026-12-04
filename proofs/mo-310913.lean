import OMAStatements.S_mo_310913

-- Problem: mo-310913
-- Upstream: formal-conjectures statements/mo-310913.lean (declaration OMA.S_mo_310913.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The difference is bounded by D times |a + b - c - d|, and the extremal coupling is explicit in the two cases p >= 1/2 and p < 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  refine ⟨fun a b c d h => ?_, ?_⟩
  · obtain ⟨ha, hb, hc, hd, h1, h2, h3, h4⟩ := h
    apply mul_le_mul_of_nonneg_left _ hD
    rw [abs_le]; constructor <;> linarith
  · rcases le_or_gt (1 / 2 : ℝ) p with h | h
    · refine ⟨1 / 2, 0, p - 1 / 2, 1 - p, ?_, ?_⟩
      · unfold OMA.S_mo_310913.coupling
        exact ⟨by norm_num, le_refl _, by linarith, by linarith, by ring, by ring, by ring, by ring⟩
      · rw [abs_of_nonneg (by linarith)]; ring
    · refine ⟨p, 1 / 2 - p, 0, 1 / 2, ?_, ?_⟩
      · unfold OMA.S_mo_310913.coupling
        exact ⟨hp, by linarith, le_refl _, by norm_num, by ring, by ring, by ring, by ring⟩
      · rw [abs_of_neg (by linarith)]; ring
