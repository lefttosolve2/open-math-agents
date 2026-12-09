import OMAStatements.S_mo_332885
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  refine ⟨⟨⟨1, 1⟩, rfl, by simp [Zsqrtd.norm]⟩, ?_⟩
  intro z h
  have h' : z.re * z.re - 3 * z.im * z.im = -1 := by
    simpa [Zsqrtd.norm] using h
  have := congrArg (Int.cast : ℤ → ZMod 3) h'
  push_cast at this
  generalize (z.re : ZMod 3) = a at this
  generalize (z.im : ZMod 3) = b at this
  revert a b; decide
