import OMAStatements.S_mo_324303
open OMA.S_mo_324303
open Set
namespace OMAAux_S_mo_324303

theorem main_aux :
    let E := EuclideanSpace ℝ (Fin 4)
    let w : E := EuclideanSpace.single 0 (1/2 : ℝ)
    (∀ y : E, ‖y‖ < 1/4 → ‖y+w‖ < 1) ∧
    (∀ y : E, HasFDerivAt (fun z : E => z+w) (ContinuousLinearMap.id ℝ E) y) ∧
    ¬ ∃ φ : E → E, (∀ y, ‖y‖ < 1/4 → φ y = y) ∧
      (∀ y, ‖y‖ < 1/4 → φ y = y+w)  := by
  intro E w
  have hw : ‖w‖ = 1/2 := by
    have := EuclideanSpace.norm_single (𝕜 := ℝ) (0 : Fin 4) (1/2 : ℝ)
    rw [show w = EuclideanSpace.single 0 (1/2 : ℝ) from rfl, this]
    norm_num
  refine ⟨fun y hy => ?_, fun y => ?_, ?_⟩
  · exact lt_of_le_of_lt (norm_add_le _ _) (by rw [hw]; linarith)
  · exact (hasFDerivAt_id y).add_const w
  · rintro ⟨φ, h1, h2⟩
    have a := h1 0 (by simp)
    have b := h2 0 (by simp)
    rw [a, zero_add] at b
    rw [← b, norm_zero] at hw
    norm_num at hw
end OMAAux_S_mo_324303

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by exact @OMAAux_S_mo_324303.main_aux
