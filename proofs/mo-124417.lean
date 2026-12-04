import OMAStatements.S_mo_124417

-- Proof against a statement another account has sent (pull request 150463); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124417.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples 1, AddSubgroup.mem_zmultiples 1, ?_⟩
  rintro ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have h1 : (k : ℚ) * 2 = 1 := by rw [hk]; norm_num
  have h2 : k * 2 = 1 := by exact_mod_cast h1
  omega
