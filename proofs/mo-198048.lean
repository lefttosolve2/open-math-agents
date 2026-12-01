import OMAStatements.S_mo_198048
import Mathlib

open MeasureTheory OMA.S_mo_198048
open scoped Pointwise

lemma volBall198048 (r : ℝ) (hr : 0 ≤ r) :
    vol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
      r ^ 2 * vol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  unfold vol
  rw [Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin 2)) hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _), finrank_euclideanSpace_fin]

lemma wBall198048 (r : ℝ) (hr : 0 ≤ r) :
    W 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
      r * vol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨c, hc⟩ : ∃ c, c = vol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨_, rfl⟩
  rw [← hc]
  have hp : IsSteinerPolynomial (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
      (Polynomial.C c * (Polynomial.X + Polynomial.C r) ^ 2) := by
    intro t ht
    rw [smul_closedBall t (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one, smul_zero,
      Real.norm_of_nonneg ht, mul_one, closedBall_add_closedBall hr ht, add_zero,
      volBall198048 _ (add_nonneg hr ht), ← hc]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
    ring
  have h : ∃ p, IsSteinerPolynomial (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) p :=
    ⟨_, hp⟩
  have hq : Classical.choose h = Polynomial.C c * (Polynomial.X + Polynomial.C r) ^ 2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ici_infinite (0 : ℝ)).mono fun t ht => ?_
    exact (Classical.choose_spec h t ht).symm.trans (hp t ht)
  unfold W
  rw [dif_pos h, hq, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [Nat.choose_one_right, show 2 - 1 = 1 from rfl, Nat.cast_ofNat]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198048.main) := by
  intro H
  obtain ⟨f, hf, h⟩ := H 2 1 one_lt_two
  obtain ⟨c, hc⟩ : ∃ c, c = vol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ one_pos).ne'
      measure_closedBall_lt_top.ne
  have hF := hf c hcpos
  obtain ⟨r, hrdef⟩ : ∃ r, r = c / f c + 1 := ⟨_, rfl⟩
  have hr1 : 0 < r := by
    rw [hrdef]
    have := div_pos hcpos hF
    linarith
  obtain ⟨R, hRdef⟩ : ∃ R, R = Real.sqrt (r ^ 2 + 1) := ⟨_, rfl⟩
  have hR : R ^ 2 = r ^ 2 + 1 := by
    rw [hRdef]
    exact Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    exact Real.sqrt_nonneg _
  have hrR : r < R := by nlinarith [hR, hR0, hr1]
  have body : ∀ s : ℝ, 0 < s →
      IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) s) := fun s hs =>
    ⟨isCompact_closedBall _ _, convex_closedBall _ _,
      ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hs)⟩⟩
  have hd : vol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) -
      vol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = c := by
    rw [volBall198048 R hR0, volBall198048 r hr1.le, ← hc, hR]
    ring
  have key := h _ _ (body r hr1) (body R (hr1.trans hrR))
    (Metric.closedBall_subset_closedBall hrR.le) (by linarith)
  rw [hd, wBall198048 R hR0, wBall198048 r hr1.le, ← hc] at key
  have h2 : f c * r = c + f c := by
    rw [hrdef, mul_add, mul_div_cancel₀ _ hF.ne', mul_one]
  have h3 : f c * (R + r) ≤ (R * c - r * c) * (R + r) :=
    mul_le_mul_of_nonneg_right key (by linarith)
  have h4 : (R * c - r * c) * (R + r) = c := by linear_combination c * hR
  have h5 : f c * r ≤ f c * R := mul_le_mul_of_nonneg_left hrR.le hF.le
  nlinarith [h2, h3, h4, h5, hF, hcpos]
