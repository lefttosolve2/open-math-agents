import OMAStatements.S_mse_903936

-- Problem: Problem solving: project crashing time
-- Upstream: formal-conjectures statements/mse-903936.lean:0 (declaration OMA.S_mse_903936.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, by decide⟩
  intro V precedence duration deadline v lo hi hlo hhi hbounds delay
  constructor
  · rintro ⟨s, hs, hsv⟩
    have ⟨h1, h2⟩ := hbounds s hs
    constructor <;> linarith
  · rintro ⟨hd0, hdh⟩
    by_cases heq : hi v - lo v = 0
    · refine ⟨lo, hlo, ?_⟩
      linarith
    · have hpos : 0 < hi v - lo v := lt_of_le_of_ne (by linarith) (Ne.symm heq)
      set t : ℝ := delay / (hi v - lo v)
      have ht0 : 0 ≤ t := div_nonneg hd0 (le_of_lt hpos)
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr hdh
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      refine ⟨fun u => (1 - t) * lo u + t * hi u, ?_, ?_⟩
      · refine ⟨fun u => ⟨?_, ?_⟩, fun u w huw => ?_⟩
        · nlinarith [(hlo.1 u).1, (hhi.1 u).1]
        · nlinarith [(hlo.1 u).2, (hhi.1 u).2]
        · nlinarith [hlo.2 u w huw, hhi.2 u w huw]
      · have ht_mul : t * (hi v - lo v) = delay := div_mul_cancel₀ delay heq
        linarith
