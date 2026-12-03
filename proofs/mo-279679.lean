import OMAStatements.S_mo_279679

open scoped InnerProductSpace
namespace D8Support
lemma whole : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x c g : E) (r s : ℝ),‖x‖ ≤ r → ‖x-c‖ ≤ s →
    ⟪x,g⟫_ℝ ≤ min (r*‖g‖) (⟪c,g⟫_ℝ+s*‖g‖) := by
  intro E _ _ x c g r s hx hc
  apply le_min
  · exact (real_inner_le_norm x g).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg g))
  · have hh := (real_inner_le_norm (x-c) g).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg g))
    rw [inner_sub_left] at hh
    linarith
end D8Support
theorem OMA.solution : type_of% @OMA.S_mo_279679.main := D8Support.whole
