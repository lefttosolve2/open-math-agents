import OMAStatements.S_mo_259119

/-!
# Symmetries of the double series in MO 259119

Proves evenness and `2 * Real.pi`-periodicity in each angular variable for the
nested infinite series `S a b` by termwise trigonometric identities (`Real.cos`
periodicity and parity), without requiring convergence of the series.
-/

namespace OMA.P_mo_259119

private lemma cos_add_int_mul_two_pi (t : ℝ) (k : ℤ) :
    Real.cos (t + (k : ℝ) * (2 * Real.pi)) = Real.cos t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show t + ((k : ℝ) + 1) * (2 * Real.pi) =
        (t + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring]
    rw [Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]
    simp only [mul_one, mul_zero, sub_zero, ih]
  | pred k ih =>
    push_cast at ih ⊢
    rw [show t + (-(k : ℝ) - 1) * (2 * Real.pi) =
        (t + -(k : ℝ) * (2 * Real.pi)) - 2 * Real.pi by ring]
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    simp only [mul_one, mul_zero, add_zero, ih]

private lemma main_aux : ∀ z x y : ℝ,
    let S : ℝ → ℝ → ℝ := fun a b =>
      ∑' n : ℤ, ∑' m : ℤ,
        Real.exp (-z * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
          Real.cos ((m : ℝ) * b) * Real.cos ((n : ℝ) * a)
    S (x + 2 * Real.pi) y = S x y ∧ S (-x) y = S x y ∧
      S x (y + 2 * Real.pi) = S x y ∧ S x (-y) = S x y := by
  intro z x y
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    rw [mul_add, cos_add_int_mul_two_pi]
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    rw [mul_neg, Real.cos_neg]
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    rw [mul_add, cos_add_int_mul_two_pi]
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    rw [mul_neg, Real.cos_neg]

end OMA.P_mo_259119

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := OMA.P_mo_259119.main_aux
