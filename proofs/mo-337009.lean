import OMAStatements.S_mo_337009

namespace OMA.P_mo_337009

theorem solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hker x y
  have hx : x ∈ f.range := hker (hg x)
  have hy : y ∈ f.range := hker (hg y)
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [← map_mul, ← map_mul, mul_comm]

end OMA.P_mo_337009

theorem OMA.solution : type_of% @OMA.S_mo_337009.main :=
  OMA.P_mo_337009.solution
