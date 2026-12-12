import OMAStatements.S_mse_3213632
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3213632.main := by
  have hr : (1 : ZMod 2) * 1 = ((-1 : ℤ) : ZMod 2) := by
    first
      | decide
      | rfl
      | (push_cast; decide)
      | simp
      | (simp; decide)
  refine ⟨⟨Zsqrtd.lift ⟨1, hr⟩⟩, fun f g => Zsqrtd.hom_ext f g ?_⟩
  have key : ∀ h : GaussianInt →+* ZMod 2, h Zsqrtd.sqrtd = 1 := by
    intro h
    have e : h Zsqrtd.sqrtd * h Zsqrtd.sqrtd = -1 := by
      rw [← map_mul, Zsqrtd.dmuld, map_intCast]
      simp
    have hall : ∀ t : ZMod 2, t * t = -1 → t = 1 := by decide
    exact hall _ e
  rw [key f, key g]
