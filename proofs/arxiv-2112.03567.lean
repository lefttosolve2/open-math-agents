import OMAStatements.S_arxiv_2112_03567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_03567.main := by
  intro β _ j k hj _
  rw [irrational_add_natCast_iff, irrational_natCast_mul_iff]
  exact ⟨fun h => h.2, fun h => ⟨Nat.pos_iff_ne_zero.mp hj, h⟩⟩
