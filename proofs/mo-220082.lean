import OMAStatements.S_mo_220082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E hψ hR hw hE
  have h1 : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hψ.inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  rw [h1, le_div_iff₀ hR]
  calc (∑ i ∈ s, a i ^ 2) * R = ∑ i ∈ s, R * a i ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ ∑ i ∈ s, w i * a i ^ 2 :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)
    _ ≤ E := hE
