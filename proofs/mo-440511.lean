import OMAStatements.S_mo_440511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  simp only [lipschitzWith_iff_dist_le_mul, Real.dist_eq]
  exact fun K f => ⟨fun H x h => by simpa using H (x + h) x, fun H x y => by simpa using H y (x - y)⟩
