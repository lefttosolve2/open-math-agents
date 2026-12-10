import OMAStatements.S_mo_250798
import Mathlib

/-!
Comparing the two minimality conditions at x and y gives the first claim. For the second, the loss
is a quadratic polynomial along the segment from x to y; minimality of x forces its linear
coefficient to be nonnegative, so the loss at y exceeds the loss at x by at least the quadratic
coefficient, which is the left-hand side; the condition at y bounds that gap.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250798.main := by
  intro E F G H _ _ _ _ _ _ _ _ A J D b α x y hα h1 h2
  have hexp : ∀ t : ℝ, OMA.S_mo_250798.l2Loss A J b α (x + t • (y - x)) =
      OMA.S_mo_250798.l2Loss A J b α x
        + 2 * t * (inner ℝ (A x - b) (A (y - x)) + α * inner ℝ (J x) (J (y - x)))
        + t ^ 2 * (‖A (y - x)‖ ^ 2 + α * ‖J (y - x)‖ ^ 2) := by
    intro t
    have e1 : A (x + t • (y - x)) - b = (A x - b) + t • A (y - x) := by
      rw [map_add, map_smul]; abel
    have e2 : J (x + t • (y - x)) = J x + t • J (y - x) := by
      rw [map_add, map_smul]
    unfold OMA.S_mo_250798.l2Loss
    rw [e1, e2, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    ring
  set L := inner ℝ (A x - b) (A (y - x)) + α * inner ℝ (J x) (J (y - x)) with hLdef
  set K := ‖A (y - x)‖ ^ 2 + α * ‖J (y - x)‖ ^ 2 with hKdef
  have hK : 0 ≤ K := by positivity
  have hL : 0 ≤ L := by
    by_contra hneg
    rw [not_le] at hneg
    have hK1 : 0 < K + 1 := by linarith
    have ht : -L / (K + 1) * (K + 1) = -L := div_mul_cancel₀ _ (ne_of_gt hK1)
    have tpos : 0 < -L / (K + 1) := div_pos (neg_pos.mpr hneg) hK1
    have hm := h1 (x + (-L / (K + 1)) • (y - x))
    rw [hexp] at hm
    have key : (-L / (K + 1)) ^ 2 * K = -(-L / (K + 1)) * L - (-L / (K + 1)) ^ 2 := by
      linear_combination (-L / (K + 1)) * ht
    nlinarith [mul_neg_of_pos_of_neg tpos hneg, sq_nonneg (-L / (K + 1))]
  have hy := hexp 1
  rw [one_smul, add_sub_cancel] at hy
  have hKeq : K = ‖A (x - y)‖ ^ 2 + α * ‖J (x - y)‖ ^ 2 := by
    rw [hKdef, ← neg_sub x y, map_neg, map_neg, norm_neg, norm_neg]
  have a1 := h1 y
  have a2 := h2 x
  have hsq : ‖D y‖ ^ 2 ≤ ‖D x‖ ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg (D x), norm_nonneg (D y)]
  · rw [← hKeq]
    nlinarith
