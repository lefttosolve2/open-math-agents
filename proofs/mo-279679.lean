import OMAStatements.S_mo_279679
open scoped InnerProductSpace
open OMA.S_mo_279679
namespace OMAAux_S_mo_279679

theorem main_aux : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x c g : E) (r s : ℝ), ‖x‖ ≤ r → ‖x-c‖ ≤ s →
    ⟪x, g⟫_ℝ ≤ min (r*‖g‖) (⟪c, g⟫_ℝ + s*‖g‖)  := by
  intro E _ _ x c g r s hx hs
  refine le_min ?_ ?_
  · exact (real_inner_le_norm x g).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg g))
  · have e : inner ℝ x g = inner ℝ c g + inner ℝ (x - c) g := by
      rw [inner_sub_left]
      ring
    rw [e]
    have := (real_inner_le_norm (x - c) g).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg g))
    linarith
end OMAAux_S_mo_279679

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by exact @OMAAux_S_mo_279679.main_aux
