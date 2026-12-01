import OMAStatements.S_mo_126161

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨(Finset.Icc 1 m).product (Finset.Icc 1 n), ?_, ?_⟩
  · simp
  · intro z hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    obtain ⟨hx0, hxm⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hy0, hyn⟩ := Finset.mem_Icc.mp hy
    refine ⟨hx0, hy0, ?_⟩
    have hx' := Nat.mul_le_mul_left (2*n+1) hxm
    have hy' := Nat.mul_le_mul_left (2*m+1) hyn
    nlinarith