import OMAReductions.R_wp_erdos_oler_conjecture_R1

open OMA.S_wp_erdos_oler_conjecture

namespace A7Oler

lemma quad (a0 b0 a1 b1 S : ℝ) (h1 : 0 ≤ a0) (h2 : 0 ≤ b0) (h3 : a0 + b0 ≤ S)
    (h4 : 0 ≤ a1) (h5 : 0 ≤ b1) (h6 : a1 + b1 ≤ S) :
    (a0 - a1) ^ 2 + (a0 - a1) * (b0 - b1) + (b0 - b1) ^ 2 ≤ S ^ 2 := by
  nlinarith [mul_nonneg h1 h4, mul_nonneg h2 h5, mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h6),
    mul_nonneg h1 h5, mul_nonneg h2 h4, mul_nonneg h1 (sub_nonneg.mpr h6),
    mul_nonneg h4 (sub_nonneg.mpr h3), mul_nonneg h2 (sub_nonneg.mpr h6),
    mul_nonneg h5 (sub_nonneg.mpr h3)]

lemma norm2 (x y : ℝ) : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

lemma tri (a : ℝ) (ha : 0 ≤ a) (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ eqTriangle a) :
    0 ≤ p 1 ∧ 0 ≤ Real.sqrt 3 * p 0 - p 1 ∧ 0 ≤ Real.sqrt 3 * (a - p 0) - p 1 := by
  have ht : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) |
      0 ≤ q 1 ∧ 0 ≤ Real.sqrt 3 * q 0 - q 1 ∧ 0 ≤ Real.sqrt 3 * (a - q 0) - q 1} := by
    intro x hx y hy α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy
    refine ⟨by nlinarith [mul_nonneg hα hx1, mul_nonneg hβ hy1],
      by nlinarith [mul_nonneg hα hx2, mul_nonneg hβ hy2], ?_⟩
    have : Real.sqrt 3 * (a - (α * x 0 + β * y 0)) - (α * x 1 + β * y 1) =
        α * (Real.sqrt 3 * (a - x 0) - x 1) + β * (Real.sqrt 3 * (a - y 0) - y 1) := by
      linear_combination (-(Real.sqrt 3 * a)) * hαβ
    rw [this]
    exact add_nonneg (mul_nonneg hα hx3) (mul_nonneg hβ hy3)
  have hsub : ({!₂[0, 0], !₂[a, 0], !₂[a / 2, a * Real.sqrt 3 / 2]} : Set (EuclideanSpace ℝ (Fin 2)))
      ⊆ {q : EuclideanSpace ℝ (Fin 2) |
      0 ≤ q 1 ∧ 0 ≤ Real.sqrt 3 * q 0 - q 1 ∧ 0 ≤ Real.sqrt 3 * (a - q 0) - q 1} := by
    intro q hq
    rcases hq with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp <;>
      nlinarith [mul_nonneg ht ha, ht]
  exact convexHull_min hsub hconv hp

lemma probe (a : ℝ) (ha : 0 ≤ a) (c : EuclideanSpace ℝ (Fin 2))
    (hc : Metric.closedBall c 1 ⊆ eqTriangle a) :
    1 ≤ c 1 ∧ 2 ≤ Real.sqrt 3 * c 0 - c 1 ∧ 2 ≤ Real.sqrt 3 * (a - c 0) - c 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have mem : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → c + !₂[x, y] ∈ eqTriangle a := by
    intro x y hxy
    apply hc
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm2, hxy, Real.sqrt_one]
  have p1 := tri a ha _ (mem 0 (-1) (by norm_num))
  have p2 := tri a ha _ (mem (-(Real.sqrt 3 / 2)) (1 / 2) (by nlinarith))
  have p3 := tri a ha _ (mem (Real.sqrt 3 / 2) (1 / 2) (by nlinarith))
  simp at p1 p2 p3
  refine ⟨by linarith [p1.1], by nlinarith [p2.2.1], by nlinarith [p3.2.2]⟩

theorem step : ∀ a : ℝ, 0 ≤ a → Packs 2 a → 2 + 2 * Real.sqrt 3 ≤ a := by
  rintro a ha ⟨c, hball, hdist⟩
  obtain ⟨h01, h02, h03⟩ := probe a ha (c 0) (hball 0)
  obtain ⟨h11, h12, h13⟩ := probe a ha (c 1) (hball 1)
  have hd := hdist 0 1 (by decide)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hd
  set t := Real.sqrt 3 with htdef
  have ht2 : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  set x0 := c 0 0
  set y0 := c 0 1
  set x1 := c 1 0
  set y1 := c 1 1
  have hD : 4 ≤ (x0 - x1) ^ 2 + (y0 - y1) ^ 2 := by
    have hnn : 0 ≤ (x0 - x1) ^ 2 + (y0 - y1) ^ 2 := by positivity
    have := Real.sq_sqrt hnn
    simp only [Real.dist_eq, sq_abs] at hd
    nlinarith [Real.sqrt_nonneg ((x0 - x1) ^ 2 + (y0 - y1) ^ 2)]
  have hq := quad (2 * (y0 - 1)) (t * (x0 - t) - (y0 - 1)) (2 * (y1 - 1)) (t * (x1 - t) - (y1 - 1))
    (t * (a - 2 * t)) (by linarith) (by nlinarith) (by nlinarith) (by linarith) (by nlinarith)
    (by nlinarith)
  have hX0 : 0 ≤ x0 - t := by nlinarith
  have hs : 0 ≤ a - 2 * t := by nlinarith
  have key : 3 * ((x0 - x1) ^ 2 + (y0 - y1) ^ 2) ≤ 3 * (a - 2 * t) ^ 2 := by
    have e1 : (2 * (y0 - 1) - 2 * (y1 - 1)) ^ 2 +
        (2 * (y0 - 1) - 2 * (y1 - 1)) * (t * (x0 - t) - (y0 - 1) - (t * (x1 - t) - (y1 - 1))) +
        (t * (x0 - t) - (y0 - 1) - (t * (x1 - t) - (y1 - 1))) ^ 2 =
        3 * ((x0 - x1) ^ 2 + (y0 - y1) ^ 2) := by
      linear_combination (x0 - x1) ^ 2 * ht2
    have e2 : (t * (a - 2 * t)) ^ 2 = 3 * (a - 2 * t) ^ 2 := by
      linear_combination (a - 2 * t) ^ 2 * ht2
    linarith
  nlinarith

end A7Oler

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1.H2 := A7Oler.step
