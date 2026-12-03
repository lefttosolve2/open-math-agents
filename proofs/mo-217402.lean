import OMAStatements.S_mo_217402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn h
  obtain ⟨a, b, h1⟩ := hq
  obtain ⟨c, d, h2⟩ := hn
  refine isUnit_iff_exists_inv.mpr ⟨a * c * m + a * q * d + b * c * n + b * d * f, ?_⟩
  linear_combination (c * n + d * f) * h1 + h2 - a * c * h
