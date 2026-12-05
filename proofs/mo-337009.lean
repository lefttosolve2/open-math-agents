import OMAStatements.S_mo_337009
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hker x y
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp (hker (MonoidHom.mem_ker.mpr (hg x)))
  obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp (hker (MonoidHom.mem_ker.mpr (hg y)))
  rw [← map_mul, ← map_mul, mul_comm]
