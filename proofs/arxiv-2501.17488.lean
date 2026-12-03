import OMAStatements.S_arxiv_2501_17488
import Mathlib
open OMA.S_arxiv_2501_17488 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_17488.main := by
  intro d D η hη g h v Δ w u X hΔ hw hu hminΔ hminw
  have hconv : Convex ℝ X := convex_closedBall _ _
  have opt : ∀ (k m u' : EuclideanSpace ℝ (Fin d)), m ∈ X → u' ∈ X →
      IsMinOn (objective η k v) X m →
      0 ≤ inner ℝ k (u' - m) + (1 / η) * inner ℝ (m - v) (u' - m) := by
    intro k m u' hm hu' hmin
    by_contra hneg
    push Not at hneg
    set a := inner ℝ k (u' - m) + (1 / η) * inner ℝ (m - v) (u' - m) with ha
    set b := (1 / (2 * η)) * ‖u' - m‖ ^ 2 with hb
    have hb0 : 0 ≤ b := by positivity
    have hden : 0 < -a + 2 * b := by linarith
    set t := (-a) / (-a + 2 * b) with ht
    have ht0 : 0 < t := div_pos (by linarith) hden
    have ht1 : t ≤ 1 := by rw [div_le_one hden]; linarith
    have hmem : m + t • (u' - m) ∈ X := hconv.add_smul_sub_mem hm hu' ⟨ht0.le, ht1⟩
    have hle := isMinOn_iff.1 hmin _ hmem
    have hexp : objective η k v (m + t • (u' - m)) = objective η k v m + t * a + t ^ 2 * b := by
      have e2 : objective η k v (m + t • (u' - m)) = objective η k v m +
          t * (inner ℝ k (u' - m) + (1 / η) * inner ℝ (m - v) (u' - m)) +
          t ^ 2 * ((1 / (2 * η)) * ‖u' - m‖ ^ 2) := by
        unfold objective
        rw [show m + t • (u' - m) - v = (m - v) + t • (u' - m) by abel, norm_add_sq_real,
          norm_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right, mul_pow,
          Real.norm_eq_abs, sq_abs]
        field_simp
        ring
      rw [e2]
    rw [hexp] at hle
    have h1 : 0 ≤ t * (a + t * b) := by nlinarith
    have h2 : 0 ≤ a + t * b := by
      by_contra hc; push Not at hc; nlinarith
    have h3 : (a + t * b) * (-a + 2 * b) = a * (b - a) := by
      rw [ht]; field_simp; ring
    have h4 : a * (b - a) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    nlinarith
  have o1 := opt g w u hw hu hminw
  have o2 := opt h Δ w hΔ hw hminΔ
  have P1 : (1 / η) * inner ℝ (w - v) (u - w) =
      (1 / (2 * η)) * (‖u - v‖ ^ 2 - ‖w - v‖ ^ 2 - ‖u - w‖ ^ 2) := by
    rw [show u - v = (u - w) + (w - v) by abel, norm_add_sq_real, real_inner_comm (u - w)]
    field_simp
    ring
  have P2 : (1 / η) * inner ℝ (Δ - v) (w - Δ) =
      (1 / (2 * η)) * (‖w - v‖ ^ 2 - ‖Δ - v‖ ^ 2 - ‖Δ - w‖ ^ 2) := by
    rw [show w - v = (w - Δ) + (Δ - v) by abel, norm_add_sq_real, real_inner_comm (w - Δ),
      norm_sub_rev w Δ]
    field_simp
    ring
  have amgm : inner ℝ (g - h) (Δ - w) ≤ η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by
    have h0 : 0 ≤ ‖(2 * η) • (g - h) - (Δ - w)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs,
      sq_abs] at h0
    rw [norm_sub_rev h g, ← sub_nonneg]
    have key : η * ‖g - h‖ ^ 2 + 1 / (4 * η) * ‖Δ - w‖ ^ 2 - inner ℝ (g - h) (Δ - w) =
        ((2 * η) ^ 2 * ‖g - h‖ ^ 2 - 2 * ((2 * η) * inner ℝ (g - h) (Δ - w)) +
          ‖Δ - w‖ ^ 2) / (4 * η) := by
      field_simp; ring
    rw [key]
    exact div_nonneg h0 (by positivity)
  have dec : inner ℝ g (Δ - u) = -inner ℝ g (u - w) - inner ℝ h (w - Δ) +
      inner ℝ (g - h) (Δ - w) := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [dec]
  have e4 : 1 / (4 * η) = (1 / (2 * η)) / 2 := by field_simp; ring
  rw [e4] at amgm ⊢
  linarith
