import OMAStatements.S_mse_492364
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_492364.main := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_generator
  have hc : ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by
    intro x y
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    exact (Commute.zpow_zpow_self g i j).eq
  exact absurd (hc (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)
