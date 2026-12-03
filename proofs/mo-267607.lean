import OMAStatements.S_mo_267607

namespace OMA.P_mo_267607

open OMA.S_mo_267607

theorem solution : ∀ lam : ℝ,
    ((∀ x y, 0 ≤ V lam x y) ↔ lam ≤ 2) ∧
    (2 < lam → ∀ M : ℝ, ∃ x y, V lam x y < M) := by
  intro lam
  constructor
  · constructor
    · intro h
      have h1 := h 1 1
      unfold V at h1
      linarith
    · intro hlam x y
      unfold V
      nlinarith [sq_nonneg (x ^ 2 - y ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  · intro hlam M
    have hd : 0 < lam - 2 := by linarith
    let t : ℝ := max 1 (|M| / (lam - 2) + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : |M| / (lam - 2) + 1 ≤ t := le_max_right _ _
    refine ⟨t, t, ?_⟩
    unfold V
    have heq : t ^ 4 + t ^ 4 - lam * t ^ 2 * t ^ 2 = -(lam - 2) * t ^ 4 := by ring
    rw [heq]
    have ht4 : t ≤ t ^ 4 := by
      have hsq : t ≤ t ^ 2 := by nlinarith
      nlinarith
    have hmul : |M| + (lam - 2) ≤ (lam - 2) * t := by
      have h := mul_le_mul_of_nonneg_left ht2 hd.le
      rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at h
      exact h
    have hM : -|M| ≤ M := neg_abs_le M
    nlinarith

end OMA.P_mo_267607

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := OMA.P_mo_267607.solution
