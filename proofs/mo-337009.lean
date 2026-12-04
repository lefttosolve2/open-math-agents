import OMAStatements.S_mo_337009
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hle x y
  have hx : x ∈ f.range := hle (MonoidHom.mem_ker.mpr (hg x))
  have hy : y ∈ f.range := hle (MonoidHom.mem_ker.mpr (hg y))
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
  obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp hy
  rw [← map_mul, ← map_mul, mul_comm]
