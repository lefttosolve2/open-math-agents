import OMAStatements.S_arxiv_2501_17488
import Mathlib

open scoped InnerProductSpace

namespace OMA.S_arxiv_2501_17488

private lemma first_order_opt {d : ℕ} {D η : ℝ} (hη : 0 < η)
    (k v a x : EuclideanSpace ℝ (Fin d))
    (ha : a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D)
    (hmin : IsMinOn (objective η k v) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) a) :
    ⟪k, a - x⟫_ℝ ≤
      (1 / (2 * η)) * ‖x - v‖ ^ 2 - (1 / (2 * η)) * ‖a - v‖ ^ 2 -
      (1 / (2 * η)) * ‖a - x‖ ^ 2 := by
  have h1 : 0 ≤ ⟪k, x - a⟫_ℝ + (1 / η) * ⟪a - v, x - a⟫_ℝ := by
    by_contra hc
    push_neg at hc
    set c := ⟪k, x - a⟫_ℝ + (1 / η) * ⟪a - v, x - a⟫_ℝ
    set t := min (1 : ℝ) ((-c * η) / (‖x - a‖ ^ 2 + 1))
    have ht_pos : 0 < t := by
      refine lt_min zero_lt_one ?_
      exact div_pos (mul_pos (neg_pos.mpr hc) hη) (by positivity)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_bound : t ≤ (-c * η) / (‖x - a‖ ^ 2 + 1) := min_le_right _ _
    have hy_mem : (1 - t) • a + t • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) D) ha hx (by linarith) ht_pos.le (by ring)
    have hle : objective η k v a ≤ objective η k v ((1 - t) • a + t • x) := hmin hy_mem
    have hy_eq : (1 - t) • a + t • x = a + t • (x - a) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hdiff_inner : ⟪k, (1 - t) • a + t • x⟫_ℝ - ⟪k, a⟫_ℝ = t * ⟪k, x - a⟫_ℝ := by
      rw [hy_eq, inner_add_right, real_inner_smul_right]
      ring
    have hdiff_norm : ‖(1 - t) • a + t • x - v‖ ^ 2 - ‖a - v‖ ^ 2 =
        2 * t * ⟪a - v, x - a⟫_ℝ + t ^ 2 * ‖x - a‖ ^ 2 := by
      have hsub : (1 - t) • a + t • x - v = (a - v) + t • (x - a) := by
        rw [hy_eq]
        abel
      rw [hsub, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      ring
    have hexpand : objective η k v ((1 - t) • a + t • x) - objective η k v a =
        t * c + (t ^ 2 / (2 * η)) * ‖x - a‖ ^ 2 := by
      unfold objective
      have : (⟪k, (1 - t) • a + t • x⟫_ℝ + 1 / (2 * η) * ‖(1 - t) • a + t • x - v‖ ^ 2) -
          (⟪k, a⟫_ℝ + 1 / (2 * η) * ‖a - v‖ ^ 2) =
          (⟪k, (1 - t) • a + t • x⟫_ℝ - ⟪k, a⟫_ℝ) +
          1 / (2 * η) * (‖(1 - t) • a + t • x - v‖ ^ 2 - ‖a - v‖ ^ 2) := by ring
      rw [this, hdiff_inner, hdiff_norm]
      dsimp only [c]
      field_simp [hη.ne']
      ring
    have hnonneg : 0 ≤ t * c + (t ^ 2 / (2 * η)) * ‖x - a‖ ^ 2 := by linarith
    have hdiv : 0 ≤ c + (t / (2 * η)) * ‖x - a‖ ^ 2 := by
      have hmul : t * (c + (t / (2 * η)) * ‖x - a‖ ^ 2) = t * c + (t ^ 2 / (2 * η)) * ‖x - a‖ ^ 2 := by
        ring
      rw [← hmul] at hnonneg
      exact nonneg_of_mul_nonneg_right hnonneg ht_pos
    have ht_mul : t * (‖x - a‖ ^ 2 + 1) ≤ -c * η := by
      rwa [le_div_iff₀ (by positivity)] at ht_le_bound
    have hterm : (t / (2 * η)) * ‖x - a‖ ^ 2 ≤ -c / 2 := by
      have h1' : t * ‖x - a‖ ^ 2 ≤ -c * η := by nlinarith [ht_pos.le]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hnorm : ‖x - v‖ ^ 2 = ‖a - v‖ ^ 2 + 2 * ⟪a - v, x - a⟫_ℝ + ‖a - x‖ ^ 2 := by
    have hx_sub : x - v = (a - v) + (x - a) := by abel
    rw [hx_sub, norm_add_sq_real, norm_sub_rev x a]
  have hinner_neg : ⟪k, a - x⟫_ℝ = -⟪k, x - a⟫_ℝ := by
    rw [← neg_sub x a, inner_neg_right]
  rw [hnorm, hinner_neg]
  have h1' : -⟪k, x - a⟫_ℝ ≤ (1 / η) * ⟪a - v, x - a⟫_ℝ := by linarith
  have heq : (1 / (2 * η)) * (‖a - v‖ ^ 2 + 2 * ⟪a - v, x - a⟫_ℝ + ‖a - x‖ ^ 2) -
      (1 / (2 * η)) * ‖a - v‖ ^ 2 - (1 / (2 * η)) * ‖a - x‖ ^ 2 =
      (1 / η) * ⟪a - v, x - a⟫_ℝ := by
    field_simp [hη.ne']
    ring
  linarith

end OMA.S_arxiv_2501_17488

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_17488.main := by
  intro d D η hη g h v Δ w u X hΔ hw hu hminΔ hminw
  have h1 := OMA.S_arxiv_2501_17488.first_order_opt hη h v Δ w hΔ hw hminΔ
  have h2 := OMA.S_arxiv_2501_17488.first_order_opt hη g v w u hw hu hminw
  have hsplit : ⟪g, Δ - u⟫_ℝ = ⟪g, w - u⟫_ℝ + ⟪h, Δ - w⟫_ℝ + ⟪g - h, Δ - w⟫_ℝ := by
    have hΔu : Δ - u = (w - u) + (Δ - w) := by abel
    rw [hΔu, inner_add_right, inner_sub_left]
    ring
  have hcs : ⟪g - h, Δ - w⟫_ℝ ≤ η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by
    have hle := real_inner_le_norm (g - h) (Δ - w)
    rw [norm_sub_rev g h] at hle
    have hsq : 0 ≤ (2 * η * ‖h - g‖ - ‖Δ - w‖) ^ 2 := sq_nonneg _
    have hmul : 4 * η * ⟪g - h, Δ - w⟫_ℝ ≤ 4 * η * (η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2) := by
      have hring : 4 * η * (η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2) =
          4 * η ^ 2 * ‖h - g‖ ^ 2 + ‖Δ - w‖ ^ 2 := by
        field_simp [hη.ne']
      rw [hring]
      nlinarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  rw [norm_sub_rev w u] at h2
  have hcomb : -(1 / (2 * η)) * ‖Δ - w‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2 =
      -(1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by
    field_simp [hη.ne']
    ring
  linarith
