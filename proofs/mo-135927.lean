import OMAStatements.S_mo_135927

namespace OMA.X_mo_135927
open Real

noncomputable def F (s : ℝ) : ℝ := cos (π * s) / 2 + cos (π * (√2 * s)) / 2

theorem cos_neg_one {x : ℝ} (h : cos (π * x) = -1) : ∃ n : ℤ, x = 2 * n + 1 := by
  have h2 : cos (π * x - π) = 1 := by rw [cos_sub_pi, h]; ring
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp h2
  refine ⟨n, ?_⟩
  have : π * x = π * (2 * n + 1) := by linarith
  exact mul_left_cancel₀ pi_ne_zero this

theorem F_gt (s : ℝ) : -1 < F s := by
  unfold F
  have h1 := neg_one_le_cos (π * s)
  have h2 := neg_one_le_cos (π * (√2 * s))
  by_contra hcon
  have e1 : cos (π * s) = -1 := by linarith
  have e2 : cos (π * (√2 * s)) = -1 := by linarith
  obtain ⟨a, ha⟩ := cos_neg_one e1
  obtain ⟨b, hb⟩ := cos_neg_one e2
  have hpos : (2 * (a : ℝ) + 1) ≠ 0 := by
    intro h0
    have : (2 * a + 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  apply irrational_sqrt_two
  refine ⟨((2 * b + 1 : ℤ) : ℚ) / ((2 * a + 1 : ℤ) : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff hpos, ← ha]
  exact hb.symm

theorem pell (k : ℕ) : ∃ n m : ℕ, Odd n ∧ Odd m ∧ n ^ 2 + 1 = 2 * m ^ 2 ∧ k + 1 ≤ m := by
  induction k with
  | zero => exact ⟨1, 1, odd_one, odd_one, by norm_num, le_refl _⟩
  | succ k ih =>
    obtain ⟨n, m, hn, hm, he, hk⟩ := ih
    refine ⟨3 * n + 4 * m, 2 * n + 3 * m, ?_, ?_, ?_, ?_⟩
    · obtain ⟨r, rfl⟩ := hn; exact ⟨3 * r + 2 * m + 1, by ring⟩
    · obtain ⟨r, rfl⟩ := hm; exact ⟨n + 3 * r + 1, by ring⟩
    · nlinarith
    · omega

theorem F_pell (n m : ℕ) (hn : Odd n) (hm : Odd m) (he : n ^ 2 + 1 = 2 * m ^ 2) (hm1 : 1 ≤ m) :
    F m = -1 / 2 - cos (π * (√2 * m - n)) / 2 ∧ 0 < √2 * m - n ∧ √2 * m - n ≤ 1 / m := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have he' : (n : ℝ) ^ 2 + 1 = 2 * (m : ℝ) ^ 2 := by exact_mod_cast he
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hprod : (√2 * m - n) * (√2 * m + n) = 1 := by nlinarith
  have hsum : 0 < √2 * m + n := by positivity
  have hpos : 0 < √2 * m - n := by
    by_contra h; have h' := not_lt.mp h; nlinarith
  have hs1 : 1 ≤ √2 := by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, hpos, ?_⟩
  · unfold F
    obtain ⟨r, hr⟩ := hm
    obtain ⟨q, hq⟩ := hn
    have c1 : cos (π * (m : ℝ)) = -1 := by
      rw [hr]; push_cast
      rw [show π * (2 * (r : ℝ) + 1) = π + (r : ℕ) * (2 * π) by ring, cos_add_nat_mul_two_pi, cos_pi]
    have c2 : cos (π * (√2 * m)) = - cos (π * (√2 * m - n)) := by
      have : π * (√2 * m) = π * (√2 * m - n) + π + (q : ℕ) * (2 * π) := by
        rw [hq]; push_cast; ring
      rw [this, cos_add_nat_mul_two_pi, cos_add_pi]
    rw [c1, c2]; ring
  · rw [le_div_iff₀ (by linarith)]
    nlinarith

theorem not_attained (s : ℝ) : ∃ t : ℝ, F t < F s := by
  have hgt := F_gt s
  set δ := F s + 1 with hδ
  have hδpos : 0 < δ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ / (π ^ 2) by positivity)
  obtain ⟨n, m, hn, hm, he, hkm⟩ := pell k
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hF, hpos, hle⟩ := F_pell n m hn hm he hm1
  refine ⟨m, ?_⟩
  rw [hF]
  set ε := √2 * m - n
  have hc := one_sub_sq_div_two_le_cos (x := π * ε)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hkm' : ((k : ℝ) + 1) ≤ m := by exact_mod_cast hkm
  have hε1 : ε ≤ 1 / ((k : ℝ) + 1) := by
    refine hle.trans ?_
    exact one_div_le_one_div_of_le (by positivity) hkm'
  have hε2 : ε ^ 2 ≤ ε := by
    have : ε ≤ 1 := hle.trans (by rw [div_le_one (by linarith)]; exact hm')
    nlinarith
  have hpi : 0 < π ^ 2 := by positivity
  have : π ^ 2 * ε ^ 2 < δ := by
    have h1 : ε < δ / π ^ 2 := lt_of_le_of_lt hε1 hk
    have h2 : ε ^ 2 < δ / π ^ 2 := lt_of_le_of_lt hε2 h1
    rwa [lt_div_iff₀ hpi, mul_comm] at h2
  nlinarith


open MeasureTheory OMA.S_mo_135927 in
theorem transform_eq0 (a b : Space 1) (η : Space 1) :
    transform ((1 / 4 : ENNReal) • (Measure.dirac a + Measure.dirac (-a) + Measure.dirac b +
      Measure.dirac (-b))) η = (1/4 : ENNReal).toReal * (Real.cos (2 * π * inner ℝ η a) +
      Real.cos (2 * π * inner ℝ η (-a)) + Real.cos (2 * π * inner ℝ η b) +
      Real.cos (2 * π * inner ℝ η (-b))) := by
  unfold transform
  have hi : ∀ c : Space 1, Integrable (fun x : Space 1 => Real.cos (2 * π * inner ℝ η x))
      (Measure.dirac c) := fun c => integrable_dirac enorm_lt_top
  rw [integral_smul_measure]
  rw [integral_add_measure ((hi _).add_measure (hi _) |>.add_measure (hi _)) (hi _)]
  rw [integral_add_measure ((hi _).add_measure (hi _)) (hi _)]
  rw [integral_add_measure (hi _) (hi _)]
  rw [integral_dirac, integral_dirac, integral_dirac, integral_dirac, smul_eq_mul]

open MeasureTheory OMA.S_mo_135927 in
theorem transform_eq (a b : Space 1) (ha : a = EuclideanSpace.single 0 (1 / 2 : ℝ))
    (hb : b = EuclideanSpace.single 0 (√2 / 2 : ℝ)) (η : Space 1) :
    transform ((1 / 4 : ENNReal) • (Measure.dirac a + Measure.dirac (-a) + Measure.dirac b +
      Measure.dirac (-b))) η = F (η 0) := by
  rw [transform_eq0]
  have hq : (1 / 4 : ENNReal).toReal = 1 / 4 := by
    rw [ENNReal.toReal_div]; norm_num
  rw [hq]
  simp only [inner_neg_right, mul_neg, Real.cos_neg]
  rw [ha, hb, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial]
  unfold F
  have e1 : 2 * π * (1 / 2 * η 0) = π * η 0 := by ring
  have e2 : 2 * π * (√2 / 2 * η 0) = π * (√2 * η 0) := by ring
  rw [e1, e2]
  ring

end OMA.X_mo_135927

open MeasureTheory OMA.S_mo_135927 OMA.X_mo_135927 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro h
  set a : Space 1 := EuclideanSpace.single 0 (1 / 2 : ℝ) with ha
  set b : Space 1 := EuclideanSpace.single 0 (√2 / 2 : ℝ) with hb
  set μ : Measure (Space 1) := (1 / 4 : ENNReal) • (Measure.dirac a + Measure.dirac (-a) +
    Measure.dirac b + Measure.dirac (-b)) with hμ
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [hμ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have hs2 : √2 / 2 ≤ 1 := by
    have : √2 ≤ 2 := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hna : ‖a‖ ≤ 1 := by rw [ha, PiLp.norm_single]; norm_num
  have hnb : ‖b‖ ≤ 1 := by
    rw [hb, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hs2
  have hsupp : μ (Metric.closedBall (0 : Space 1) 1)ᶜ = 0 := by
    have hm : MeasurableSet (Metric.closedBall (0 : Space 1) 1)ᶜ := measurableSet_closedBall.compl
    simp only [hμ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
    simp [Set.indicator, mem_closedBall_zero_iff, norm_neg, hna, hnb]
  have hrefl : Measure.map (fun x : Space 1 => -x) μ = μ := by
    have hneg : Measurable (fun x : Space 1 => -x) := measurable_neg
    rw [hμ, Measure.map_smul, Measure.map_add _ _ hneg, Measure.map_add _ _ hneg,
      Measure.map_add _ _ hneg, Measure.map_dirac' hneg, Measure.map_dirac' hneg,
      Measure.map_dirac' hneg, Measure.map_dirac' hneg]
    simp only [neg_neg]
    congr 1
    abel
  obtain ⟨ξ, hξ⟩ := h 1 (Metric.closedBall 0 1) (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩
    (by intro x; simp [mem_closedBall_zero_iff, norm_neg]) μ hsupp hrefl
  obtain ⟨t, ht⟩ := not_attained (ξ 0)
  have := hξ (EuclideanSpace.single 0 t)
  rw [hμ, transform_eq a b ha hb, transform_eq a b ha hb] at this
  simp at this
  linarith
