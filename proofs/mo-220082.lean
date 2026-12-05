import OMAStatements.S_mo_220082
import Mathlib

/-!
# Proof for mo-220082: Orthonormal tail estimate from weighted energy bound

By orthonormality of `ψ`, `‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2`.
Multiplying by `R > 0` and comparing termwise using `R ≤ w i` for `i ∈ s` gives
`R * ‖∑ i ∈ s, a i • ψ i‖ ^ 2 ≤ ∑ i ∈ s, w i * (a i) ^ 2 ≤ E`, hence `≤ E / R`.
-/

open OMA.S_mo_220082

/-- Proof of `OMA.S_mo_220082.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E hψ hR hw hE
  have hnorm_sq : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    have hdiag : ∑ j ∈ s, inner ℝ (a i • ψ i) (a j • ψ j) = a i * a i := by
      have hterm : ∀ j ∈ s, inner ℝ (a i • ψ i) (a j • ψ j) = if i = j then a i * a j else 0 := by
        intro j _
        rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_smul_right,
          orthonormal_iff_ite.mp hψ i j, mul_ite, mul_one, mul_zero, mul_ite, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hi]
    rw [hdiag, sq]
  rw [hnorm_sq, le_div_iff₀ hR]
  calc
    (∑ i ∈ s, a i ^ 2) * R = ∑ i ∈ s, R * a i ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ ∑ i ∈ s, w i * a i ^ 2 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)
    _ ≤ E := hE
