import OMAStatements.S_mo_444233
import Mathlib

/-! Disproof. Take `a = q = 1` (positive and coprime). The strict bounds `-1 < 2u < 1` and
`-1 < 2v < 1` force the integers `u` and `v` to be `0`, so `a u + q v = 0 ≠ 1`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444233.main) := by
  intro h
  obtain ⟨u, v, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h 1 1 one_pos one_pos (Nat.coprime_one_left 1)
  push_cast at h1 h2 h3 h4 h5
  omega
