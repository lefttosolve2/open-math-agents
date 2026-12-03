import OMAStatements.S_mo_337009

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hker x y
  have hx : x ∈ f.range := hker (by simp [MonoidHom.mem_ker, hg x])
  have hy : y ∈ f.range := hker (by simp [MonoidHom.mem_ker, hg y])
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  rw [← map_mul, ← map_mul, mul_comm]
