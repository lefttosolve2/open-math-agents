import OMAStatements.S_arxiv_2501_17488
import Mathlib

/-!
First-order optimality on the convex ball: if p minimises the objective with linear part c
and q is in the ball, moving from p towards q cannot decrease the objective, which gives
a three-point inequality. Apply it twice and bound the cross term by Cauchy-Schwarz and Young.
-/

open InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_17488.main := by
  intro d D η hη g h v Δ w u X hΔ hw hu hmin1 hmin2
  have hX : Convex ℝ X := convex_closedBall 0 D
  have hk : 0 < 1 / (2 * η) := one_div_pos.mpr (by linarith)
  have lim : ∀ A B : ℝ, 0 ≤ B → (∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * A + t ^ 2 * B) → 0 ≤ A := by
    intro A B hB hall
    by_contra hneg
    have hAn : A < 0 := lt_of_not_ge hneg
    have hden : 0 < B - A := by linarith
    obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = -A / (B - A) := ⟨_, rfl⟩
    have ht : t * (B - A) = -A := by rw [htdef]; exact div_mul_cancel₀ _ hden.ne'
    have ht0 : 0 < t := by rw [htdef]; exact div_pos (by linarith) hden
    have ht1 : t ≤ 1 := by rw [htdef, div_le_one hden]; linarith
    have h1 := hall t ht0 ht1
    have e : t * A + t ^ 2 * B = t ^ 2 * A := by linear_combination t * ht
    nlinarith [mul_pos ht0 ht0]
  have key : ∀ c p q : EuclideanSpace ℝ (Fin d), p ∈ X → q ∈ X →
      IsMinOn (OMA.S_arxiv_2501_17488.objective η c v) X p →
      ⟪c, p - q⟫_ℝ ≤ (1 / (2 * η)) * (‖q - v‖ ^ 2 - ‖q - p‖ ^ 2 - ‖p - v‖ ^ 2) := by
    intro c p q hp hq hmin
    have hineq : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ t * (⟪c, q - p⟫_ℝ + 2 * (1 / (2 * η)) * ⟪p - v, q - p⟫_ℝ) +
          t ^ 2 * ((1 / (2 * η)) * ‖q - p‖ ^ 2) := by
      intro t ht0 ht1
      have hmem : p + t • (q - p) ∈ X := hX.add_smul_sub_mem hp hq ⟨ht0.le, ht1⟩
      have h1 := isMinOn_iff.mp hmin _ hmem
      simp only [OMA.S_arxiv_2501_17488.objective] at h1
      have e1 : p + t • (q - p) - v = (p - v) + t • (q - p) := by abel
      rw [e1, norm_add_sq_real] at h1
      simp only [inner_add_right, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0] at h1
      nlinarith [h1]
    have hA := lim _ _ (mul_nonneg hk.le (sq_nonneg _)) hineq
    have hpol : ‖q - v‖ ^ 2 = ‖q - p‖ ^ 2 + 2 * ⟪q - p, p - v⟫_ℝ + ‖p - v‖ ^ 2 := by
      have e2 : q - v = (q - p) + (p - v) := by abel
      rw [e2, norm_add_sq_real]
    have hneg : ⟪c, p - q⟫_ℝ = -⟪c, q - p⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [hpol, hneg, real_inner_comm (p - v) (q - p)]
    linarith
  have h1 := key h Δ w hΔ hw hmin1
  have h2 := key g w u hw hu hmin2
  have hdec : ⟪g, Δ - u⟫_ℝ = ⟪g, w - u⟫_ℝ + ⟪h, Δ - w⟫_ℝ + ⟪g - h, Δ - w⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have hcs : ⟪g - h, Δ - w⟫_ℝ ≤ ‖g - h‖ * ‖Δ - w‖ := real_inner_le_norm _ _
  have hyoung : ‖g - h‖ * ‖Δ - w‖ ≤ η * ‖g - h‖ ^ 2 + (1 / (2 * η) / 2) * ‖Δ - w‖ ^ 2 := by
    have e : (1 / (2 * η) / 2) * ‖Δ - w‖ ^ 2 = ‖Δ - w‖ ^ 2 / (4 * η) := by ring
    rw [e, ← sub_le_iff_le_add', le_div_iff₀ (by linarith : (0 : ℝ) < 4 * η)]
    nlinarith [sq_nonneg (2 * η * ‖g - h‖ - ‖Δ - w‖)]
  rw [norm_sub_rev w Δ] at h1
  have h4 : (1 : ℝ) / (4 * η) = 1 / (2 * η) / 2 := by ring
  rw [h4, norm_sub_rev h g]
  linarith
