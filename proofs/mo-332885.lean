import OMAStatements.S_mo_332885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  constructor
  · refine ⟨⟨1, 1⟩, rfl, ?_⟩
    simp [Zsqrtd.norm_def]
  · intro z h
    rw [Zsqrtd.norm_def] at h
    have h2 : ((z.re * z.re - 3 * z.im * z.im : ℤ) : ZMod 3) = ((-1 : ℤ) : ZMod 3) := by rw [h]
    push_cast at h2
    generalize (z.re : ZMod 3) = a at h2
    generalize (z.im : ZMod 3) = b at h2
    revert a b
    decide
