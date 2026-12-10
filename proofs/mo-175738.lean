import OMAStatements.S_mo_175738
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h : ((2 : ZMod 4), (0 : ZMod 2)) = (2 : ℕ) • ((1 : ZMod 4), (0 : ZMod 2)) := by decide
  have hne : f ((2 : ZMod 4), (0 : ZMod 2)) ≠ 0 := by
    intro h0
    have := f.injective (h0.trans (map_zero f).symm)
    revert this; decide
  rw [h, map_nsmul] at hne ⊢
  generalize f ((1 : ZMod 4), (0 : ZMod 2)) = x at hne ⊢
  obtain ⟨a, b⟩ := x
  revert a b; decide
