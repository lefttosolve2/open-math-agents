import OMAStatements.S_mse_449863
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_449863.main := by
  intro n A B₀ ⟨x₀, hx₀, huniq⟩ B
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h : A.mulVec (x - y + x₀) = B₀ := by
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, hxy, sub_self, zero_add, hx₀]
    have e := huniq _ h
    calc x = (x - y + x₀) - x₀ + y := by abel
      _ = x₀ - x₀ + y := by rw [e]
      _ = y := by abel
  have hsurj : Function.Surjective A.mulVec := by
    have hl : Function.Injective (Matrix.mulVecLin A) := hinj
    exact LinearMap.injective_iff_surjective.mp hl
  obtain ⟨x, hx⟩ := hsurj B
  exact ⟨x, hx, fun y hy => hinj (hy.trans hx.symm)⟩
