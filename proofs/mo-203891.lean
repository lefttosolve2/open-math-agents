import OMAStatements.S_mo_203891

-- Problem: Do J-holomorphic curves very nearly fail to be an immersion near the bubbling points?
-- Upstream: formal-conjectures statements/mo-203891.lean:0 (declaration OMA.S_mo_203891.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t hs ht ht0
  have dx : deriv (fun w : ℂ => w ^ 2) s = 2 * s := by simp
  have dy : deriv (fun _ : ℂ => t) s = 0 := by simp
  have dz : deriv (id : ℂ → ℂ) s = 1 := by simp
  unfold OMA.S_mo_203891.stretch
  simp only [dx, dy, dz, id]
  have e1 : s ^ 2 * 0 - t * (2 * s) = -(2 * t * s) := by ring
  have e2 : s ^ 2 * 1 - s * (2 * s) = -(s ^ 2) := by ring
  have e3 : t * 1 - s * 0 = t := by ring
  rw [e1, e2, e3]
  simp only [norm_neg, norm_mul, norm_pow]
  have ht' : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h2]
  set a := ‖s‖ with ha
  set b := ‖t‖ with hb
  have a0 : 0 ≤ a := norm_nonneg _
  have D : 0 < (a^2)^2 + b^2 + a^2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have a2 : a^2 ≤ 1 := pow_le_one₀ a0 hs
  have b2 : b^2 ≤ b := by nlinarith
  have a4 : (a^2)^2 ≤ a^2 := by nlinarith
  nlinarith [mul_nonneg a0 a0, sq_nonneg (a^2), mul_pos ht' ht', mul_nonneg (mul_nonneg a0 a0) (le_of_lt (mul_pos ht' ht'))]

