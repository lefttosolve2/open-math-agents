import OMAStatements.S_mo_429258

open Set

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  have hd : Dense (AddSubgroup.closure {Real.pi, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_pi)
  apply not_irrational_one
  apply h 1
  intro n
  have hn : (0 : ℝ) < 1 / (n.factorial : ℝ) := by positivity
  obtain ⟨y, hy, hy'⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hn)
  obtain ⟨a,b,hab⟩ := AddSubgroup.mem_closure_pair.mp hy
  have he : (a : ℝ) * 1 * Real.pi + b = y := by simpa [zsmul_eq_mul] using hab
  exact ⟨a,b,he ▸ hy'.1,he ▸ hy'.2⟩
