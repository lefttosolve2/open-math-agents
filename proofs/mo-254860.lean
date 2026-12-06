import OMAStatements.S_mo_254860
import Mathlib

/-! Multiplication by the semi-invariant `b` works: `g (b x) = (g b) (g x) = χ(g) b (g x)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_254860.main := by
  intro G K _ _ A χ _ b hb hχ
  refine ⟨LinearMap.mulLeft K b, ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at h
    exact mul_left_cancel₀ hb h
  · intro y
    exact ⟨b⁻¹ * y, by rw [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hb]⟩
  · intro g x
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, A.act_mulK, hχ]
    ring
