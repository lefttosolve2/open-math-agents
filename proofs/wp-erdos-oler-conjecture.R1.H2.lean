import OMAReductions.R_wp_erdos_oler_conjecture_R1

open OMA.S_wp_erdos_oler_conjecture

lemma oler_key (A1 u1 B1 A2 u2 B2 : ℝ) (hA1 : 0 ≤ A1) (hu1 : 0 ≤ u1) (hB1 : 0 ≤ B1)
    (hA2 : 0 ≤ A2) (hu2 : 0 ≤ u2) (hB2 : 0 ≤ B2)
    (h : A1 + 2 * u1 + B1 = A2 + 2 * u2 + B2) :
    (A1 - A2) ^ 2 + 2 * (A1 - A2) * (u1 - u2) + 4 * (u1 - u2) ^ 2 ≤
      (A1 + 2 * u1 + B1) ^ 2 := by
  have e : B2 = A1 + 2 * u1 + B1 - A2 - 2 * u2 := by linarith
  subst e
  nlinarith [mul_nonneg hA1 hu1, mul_nonneg hA1 hB1, mul_nonneg hu1 hB1,
    mul_nonneg hA2 hu2, mul_nonneg hA2 hB2, mul_nonneg hu2 hB2,
    mul_nonneg hA1 hA2, mul_nonneg hA1 hu2, mul_nonneg hA1 hB2,
    mul_nonneg hu1 hA2, mul_nonneg hu1 hu2, mul_nonneg hu1 hB2,
    mul_nonneg hB1 hA2, mul_nonneg hB1 hu2, mul_nonneg hB1 hB2]

lemma oler_pt0 (x y : ℝ) : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 0 = x := by simp

lemma oler_pt1 (x y : ℝ) : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 1 = y := by simp

lemma oler_mem (c : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    (!₂[c 0 + u, c 1 + v] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall c 1 := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
  simp [sq_abs]
  linarith [huv]

lemma oler_tri (a : ℝ) (ha : 0 ≤ a) (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ eqTriangle a) :
    0 ≤ p 1 ∧ 0 ≤ Real.sqrt 3 * p 0 - p 1 ∧ 0 ≤ Real.sqrt 3 * (a - p 0) - p 1 := by
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsub : eqTriangle a ⊆ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧
      0 ≤ Real.sqrt 3 * p 0 - p 1 ∧ 0 ≤ Real.sqrt 3 * (a - p 0) - p 1} := by
    apply convexHull_min
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> simp only [Set.mem_setOf_eq] <;>
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith [mul_nonneg h3 ha]
    · intro x hx y hy s t hs ht hst
      simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      obtain ⟨hx1, hx2, hx3⟩ := hx
      obtain ⟨hy1, hy2, hy3⟩ := hy
      have e2 : Real.sqrt 3 * (s * x 0 + t * y 0) - (s * x 1 + t * y 1) =
          s * (Real.sqrt 3 * x 0 - x 1) + t * (Real.sqrt 3 * y 0 - y 1) := by ring
      have e3 : Real.sqrt 3 * (a - (s * x 0 + t * y 0)) - (s * x 1 + t * y 1) =
          s * (Real.sqrt 3 * (a - x 0) - x 1) + t * (Real.sqrt 3 * (a - y 0) - y 1) := by
        rw [show t = 1 - s by linarith]; ring
      refine ⟨add_nonneg (mul_nonneg hs hx1) (mul_nonneg ht hy1), ?_, ?_⟩
      · rw [e2]; exact add_nonneg (mul_nonneg hs hx2) (mul_nonneg ht hy2)
      · rw [e3]; exact add_nonneg (mul_nonneg hs hx3) (mul_nonneg ht hy3)
  exact hsub hp

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1.H2 := by
  intro a ha hpack
  obtain ⟨c, hc1, hc2⟩ := hpack
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcen : ∀ i, 0 ≤ c i 1 - 1 ∧ 0 ≤ Real.sqrt 3 * c i 0 - c i 1 - 2 ∧
      0 ≤ Real.sqrt 3 * (a - c i 0) - c i 1 - 2 := by
    intro i
    have q1 := (oler_tri a ha _ (hc1 i (oler_mem (c i) 0 (-1) (by norm_num)))).1
    have q2 := (oler_tri a ha _ (hc1 i (oler_mem (c i) (-(Real.sqrt 3 / 2)) (1 / 2)
      (by linear_combination h3 / 4)))).2.1
    have q3 := (oler_tri a ha _ (hc1 i (oler_mem (c i) (Real.sqrt 3 / 2) (1 / 2)
      (by linear_combination h3 / 4)))).2.2
    rw [oler_pt1] at q1
    rw [oler_pt0, oler_pt1] at q2 q3
    have e2 : Real.sqrt 3 * (c i 0 + -(Real.sqrt 3 / 2)) - (c i 1 + 1 / 2) =
        Real.sqrt 3 * c i 0 - c i 1 - 2 := by linear_combination (-1 / 2 : ℝ) * h3
    have e3 : Real.sqrt 3 * (a - (c i 0 + Real.sqrt 3 / 2)) - (c i 1 + 1 / 2) =
        Real.sqrt 3 * (a - c i 0) - c i 1 - 2 := by linear_combination (-1 / 2 : ℝ) * h3
    refine ⟨by linarith, by linarith, by linarith⟩
  have hd := hc2 0 1 (by decide)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hd
  simp only [Real.dist_eq, sq_abs] at hd
  set S := (c 0 0 - c 1 0) ^ 2 + (c 0 1 - c 1 1) ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hS4 : 4 ≤ S := by
    have hsq := Real.sq_sqrt hS0
    have hn := Real.sqrt_nonneg S
    nlinarith
  obtain ⟨u1, A1, B1⟩ := hcen 0
  obtain ⟨u2, A2, B2⟩ := hcen 1
  have hk := oler_key _ _ _ _ _ _ A1 u1 B1 A2 u2 B2 (by ring)
  set t := Real.sqrt 3 * a - 6 with ht
  have htt : Real.sqrt 3 * c 0 0 - c 0 1 - 2 + 2 * (c 0 1 - 1) +
      (Real.sqrt 3 * (a - c 0 0) - c 0 1 - 2) = t := by rw [ht]; ring
  rw [htt] at hk
  have hQ : (Real.sqrt 3 * c 0 0 - c 0 1 - 2 - (Real.sqrt 3 * c 1 0 - c 1 1 - 2)) ^ 2 +
      2 * (Real.sqrt 3 * c 0 0 - c 0 1 - 2 - (Real.sqrt 3 * c 1 0 - c 1 1 - 2)) *
        (c 0 1 - 1 - (c 1 1 - 1)) + 4 * (c 0 1 - 1 - (c 1 1 - 1)) ^ 2 = 3 * S := by
    rw [hS]; linear_combination (c 0 0 - c 1 0) ^ 2 * h3
  rw [hQ] at hk
  have ht0 : 0 ≤ t := by rw [← htt]; linarith
  have ht2 : 2 * Real.sqrt 3 ≤ t := by nlinarith
  by_contra hcon
  push Not at hcon
  have := mul_lt_mul_of_pos_left hcon h3p
  nlinarith
