import OMAStatements.S_mo_324303

namespace OMA.P_mo_324303
open OMA.S_mo_324303 Set

theorem solution :
    let E := EuclideanSpace ℝ (Fin 4)
    let w : E := EuclideanSpace.single 0 (1/2 : ℝ)
    (∀ y : E, ‖y‖ < 1/4 → ‖y+w‖ < 1) ∧
    (∀ y : E, HasFDerivAt (fun z : E => z+w) (ContinuousLinearMap.id ℝ E) y) ∧
    ¬ ∃ φ : E → E, (∀ y, ‖y‖ < 1/4 → φ y = y) ∧
      (∀ y, ‖y‖ < 1/4 → φ y = y+w) := by
  dsimp only
  have hwnorm : ‖(EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_single, Real.norm_of_nonneg (by norm_num)]
  refine ⟨fun y hy => ?_, fun y => (hasFDerivAt_id y).add_const _, ?_⟩
  · calc ‖y + EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ)‖
        ≤ ‖y‖ + ‖EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ)‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := by linarith [hwnorm]
      _ < 1 := by norm_num
  · rintro ⟨φ, h1, h2⟩
    have h01 := h1 0 (by simp)
    have h02 := h2 0 (by simp)
    have hw0 : (EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 4)) = 0 := by
      rw [zero_add] at h02
      exact h02.symm.trans h01
    rw [hw0, norm_zero] at hwnorm
    norm_num at hwnorm

end OMA.P_mo_324303

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := OMA.P_mo_324303.solution
