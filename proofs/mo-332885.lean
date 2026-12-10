import OMAStatements.S_mo_332885
import Mathlib

theorem mo332885_aux : ∀ x y : ZMod 3, x * x - 3 * y * y ≠ -1 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  refine ⟨⟨⟨1, 1⟩, rfl, ?_⟩, ?_⟩
  · simp [Zsqrtd.norm_def]
  · intro z h
    rw [Zsqrtd.norm_def] at h
    have h' := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at h'
    exact mo332885_aux _ _ h'
