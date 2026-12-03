import OMAStatements.S_mo_124337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  unfold OMA.S_mo_124337.good
  constructor
  · have : ∀ S : Finset (ZMod 2 × ZMod 2), ((∀ u ∈ S, u.1 * u.2 = 0) ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.1 * v.2 + u.2 * v.1 ≠ 0) → S.card ≤ 2 := by
      decide
    exact this
  · exact ⟨{(0, 1), (1, 0)}, by decide, by decide⟩

