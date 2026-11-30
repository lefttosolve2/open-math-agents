import OMAStatements.S_mo_429258

open Set

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  have hDense : Dense (AddSubgroup.closure ({Real.pi, (1 : ℝ)} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_pi)
  have hsmall (n : ℕ) : ∃ a b : ℤ, 0 < (a : ℝ) * 1 * Real.pi + b ∧
      (a : ℝ) * 1 * Real.pi + b < 1 / (n.factorial : ℝ) := by
    have hp : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    obtain ⟨z, hz, hzg⟩ := hDense.inter_open_nonempty _ isOpen_Ioo
      (nonempty_Ioo.mpr (one_div_pos.mpr hp))
    obtain ⟨a, b, rfl⟩ := AddSubgroup.mem_closure_pair.mp hzg
    exact ⟨a, b, by simpa [zsmul_eq_mul] using hz⟩
  exact (by norm_num : ¬ Irrational (1 : ℝ)) (h 1 hsmall)
