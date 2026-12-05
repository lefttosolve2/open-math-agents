import OMAStatements.S_mo_392907

-- Problem: MathOverflow 392907 (Zygmund second-difference estimate for Lipschitz functions)
-- Upstream: formal-conjectures statements/mo-392907.lean:0 (declaration OMA.S_mo_392907.main)
-- Credit: @chikchikchak (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by
  intro f K hK x h hh
  have hpos : 0 < |h| := abs_pos.mpr hh
  rw [div_le_iff₀ hpos]
  have h1 := hK (x - h) x
  have h2 := hK (x + h) x
  rw [show x - h - x = -h by ring, abs_neg] at h1
  rw [show x + h - x = h by ring] at h2
  calc |f (x - h) + f (x + h) - 2 * f x|
      = |(f (x - h) - f x) + (f (x + h) - f x)| := by ring_nf
    _ ≤ |f (x - h) - f x| + |f (x + h) - f x| := abs_add_le _ _
    _ ≤ K * |h| + K * |h| := add_le_add h1 h2
    _ = 2 * K * |h| := by ring
