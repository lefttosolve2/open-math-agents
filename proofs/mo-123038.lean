import OMAStatements.S_mo_123038

-- Proof against a statement another account has sent (pull request 147034); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123038.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hD : (0 : ℝ) < 1 - x ^ 2 - y ^ 2 := by linarith
  have hD' : (1 - x ^ 2 - y ^ 2) ≠ 0 := hD.ne'
  have h2 : 1 + (x ^ 2 + y ^ 2) / (1 - x ^ 2 - y ^ 2) = 1 / (1 - x ^ 2 - y ^ 2) := by
    field_simp
    ring
  rw [h2]
  have h3 : (1 - y ^ 2) * (1 - x ^ 2) - (x * y) ^ 2 = 1 - x ^ 2 - y ^ 2 := by ring
  rw [h3]
  field_simp
