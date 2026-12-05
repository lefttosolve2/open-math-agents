import OMAStatements.S_mo_129138

/-!
# Univalent Koebe-like Mobius function z / (1 - z) on the open unit disk

Proves both parts of `OMA.S_mo_129138.main`: the power series expansion
`∑' n : ℕ, z^(n+1) = z / (1 - z)` on `‖z‖ < 1` via the complex geometric series,
and injectivity of `z ↦ z / (1 - z)` on the open unit disk.
-/

namespace OMA.P_mo_129138

private lemma main_aux :
    (∀ z : ℂ, ‖z‖ < 1 → (∑' n : ℕ, z ^ (n + 1)) = z / (1 - z)) ∧
    (∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → z / (1 - z) = w / (1 - w) → z = w) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hgeom : (∑' n : ℕ, z ^ n) = (1 - z)⁻¹ :=
      (hasSum_geometric_of_norm_lt_one hz).tsum_eq
    calc
      (∑' n : ℕ, z ^ (n + 1)) = ∑' n : ℕ, z ^ n * z := by
        refine tsum_congr fun n => ?_
        rw [pow_succ]
      _ = (∑' n : ℕ, z ^ n) * z := tsum_mul_right
      _ = (1 - z)⁻¹ * z := by rw [hgeom]
      _ = z / (1 - z) := by rw [div_eq_mul_inv, mul_comm]
  · intro z w hz hw hEq
    have hz1 : 1 - z ≠ 0 := by
      intro h0
      have h1 : z = 1 := sub_eq_zero.mp h0 |>.symm
      rw [h1, norm_one] at hz
      exact lt_irrefl (1 : ℝ) hz
    have hw1 : 1 - w ≠ 0 := by
      intro h0
      have h1 : w = 1 := sub_eq_zero.mp h0 |>.symm
      rw [h1, norm_one] at hw
      exact lt_irrefl (1 : ℝ) hw
    field_simp [hz1, hw1] at hEq
    linear_combination hEq

end OMA.P_mo_129138

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := OMA.P_mo_129138.main_aux
