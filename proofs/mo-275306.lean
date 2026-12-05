import OMAStatements.S_mo_275306

-- Proof against a statement another account has sent (pull request 157737); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275306.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro alpha N ha0 ha1 hN
  have e1 : ∫ x in (0 : ℝ)..N, x ^ (-alpha) = N ^ (-alpha + 1) / (-alpha + 1) := by
    rw [integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith)]; ring
  have e2 : ∫ x in (0 : ℝ)..N, x ^ (1 - alpha) = N ^ (1 - alpha + 1) / (1 - alpha + 1) := by
    rw [integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith)]; ring
  rw [e1, e2]
  have h3 : N ^ (1 - alpha + 1) = N * N ^ (-alpha + 1) := by
    rw [show (1 - alpha + 1) = 1 + (-alpha + 1) by ring, Real.rpow_add hN, Real.rpow_one]
  have h4 : N ^ (2 - alpha) = N * N ^ (-alpha + 1) := by
    rw [show (2 - alpha) = 1 + (-alpha + 1) by ring, Real.rpow_add hN, Real.rpow_one]
  rw [h3, h4]
  rw [show (-alpha + 1) = 1 - alpha by ring, show (1 - alpha + 1) = 2 - alpha by ring]
  have hne1 : (1 - alpha) ≠ 0 := by linarith
  have hne2 : (2 - alpha) ≠ 0 := by linarith
  field_simp
  ring
