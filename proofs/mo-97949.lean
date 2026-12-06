import OMAStatements.S_mo_97949
import Mathlib

/-! `adj u w` says `w 0 = u 1` and `adj w v` says `w 1 = v 0`, so `w = ![u 1, v 0]` is the only
solution; the witnesses are `![u 0, u 1, v 0]` and `![u 1, v 0, v 1]`. -/

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  refine ⟨![u 1, v 0], ⟨⟨![u 0, u 1, v 0], rfl, rfl, rfl, rfl⟩,
    ⟨![u 1, v 0, v 1], rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  intro w hw
  obtain ⟨⟨t, -, h1, h2, -⟩, ⟨s, -, h3, h4, -⟩⟩ := hw
  funext i
  fin_cases i
  · exact h2.symm.trans h1
  · exact h3.symm.trans h4
