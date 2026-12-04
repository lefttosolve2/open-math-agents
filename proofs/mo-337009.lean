import OMAStatements.S_mo_337009

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hker x y
  have hx : x ∈ f.range := hker (by simp [MonoidHom.mem_ker, hg])
  have hy : y ∈ f.range := hker (by simp [MonoidHom.mem_ker, hg])
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [← map_mul, ← map_mul, mul_comm]
