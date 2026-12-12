import OMAStatements.S_mo_246819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_246819.main := by
  intro R _ x y u v
  constructor <;> simp only [OMA.S_mo_246819.mixed, OMA.S_mo_246819.curvature] <;> noncomm_ring
