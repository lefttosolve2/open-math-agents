import OMAStatements.S_mo_220082
open OMA.S_mo_220082
namespace OMAAux_S_mo_220082

theorem main_aux : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℕ → H) (a w : ℕ → ℝ) (s : Finset ℕ) (R E : ℝ),
    Orthonormal ℝ ψ → 0 < R → (∀ i ∈ s, R ≤ w i) →
    (∑ i ∈ s, w i * (a i) ^ 2) ≤ E →
    ‖∑ i ∈ s, a i • ψ i‖ ^ 2 ≤ E / R  := by
  intro H _ _ ψ a w s R E hψ hR hw hE
  rw [le_div_iff₀ hR]
  have e : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hψ.inner_sum]
    simp [pow_two]
  rw [e, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) hE
  rw [mul_comm (w i)]
  exact mul_le_mul_of_nonneg_left (hw i hi) (sq_nonneg _)
end OMAAux_S_mo_220082

theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by exact @OMAAux_S_mo_220082.main_aux
