import OMAStatements.S_mo_199839
import Mathlib.Tactic

open OMA.S_mo_199839 Set

private theorem tail_nonneg {ι : Type} [Fintype ι] (p : ℝ) (x : ι → ℂ) :
    0 ≤ ∑ i, ‖x i‖ ^ p :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

private theorem lower_bound {ι : Type} [Fintype ι] {p : ℝ} (hp : 0 < p)
    (x y : Vector ι) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ a : Phase, v ≤ gaugePow p
      (x.1 - a.val * y.1, x.2.1 - a.val * y.2.1, fun i => x.2.2 i - a.val * y.2.2 i)) :
    v ≤ phaseDist p x y ^ p := by
  let : Nonempty Phase := ⟨⟨1, norm_one⟩⟩
  have hlow := le_ciInf h
  unfold phaseDist
  rw [← Real.rpow_mul (hv.trans hlow), one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  exact hlow

private theorem split_bound {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * (1 / 2 : ℝ) ^ p ≤ x ^ p + (1 - x) ^ p ∧
    (x ≠ 1 / 2 → 2 * (1 / 2 : ℝ) ^ p < x ^ p + (1 - x) ^ p) := by
  have hs := strictConvexOn_rpow hp
  have havg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (1 - x) = 1 / 2 := by
    simp only [smul_eq_mul]
    ring
  have hlt (hne : x ≠ 1 / 2) :
      2 * (1 / 2 : ℝ) ^ p < x ^ p + (1 - x) ^ p := by
    have hdiff : x ≠ 1 - x := fun h => hne (by linarith)
    have hh := hs.2 hx (sub_nonneg.mpr hx') hdiff
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    rw [havg] at hh
    simp only [smul_eq_mul] at hh
    linarith
  refine ⟨?_, hlt⟩
  by_cases h : x = 1 / 2
  · rw [h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, two_mul]
  · exact (hlt h).le

theorem OMA.solution : type_of% @OMA.S_mo_199839.main := by
  intro ι _ p q hp hq
  rintro ⟨z, hz, h₁, h₂⟩
  let : Nonempty Phase := ⟨⟨1, norm_one⟩⟩
  let x := ‖z.1‖
  let y := ‖z.2.1‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hsum : x ^ q + y ^ q ≤ 1 := by
    unfold gaugePow at hz
    exact (le_add_of_nonneg_right (tail_nonneg q z.2.2)).trans_eq hz
  have hx' : x ≤ 1 := by
    apply (Real.rpow_le_rpow_iff hx zero_le_one hq0).mp
    rw [Real.one_rpow]
    linarith [Real.rpow_nonneg hy q]
  have hy' : y ≤ 1 := by
    apply (Real.rpow_le_rpow_iff hy zero_le_one hq0).mp
    rw [Real.one_rpow]
    linarith [Real.rpow_nonneg hx q]
  have haxes : phaseDist p (axis₁ ι) (axis₂ ι) = (2 : ℝ) ^ (1 / p) := by
    unfold phaseDist
    have hconst (a : Phase) :
        gaugePow p ((axis₁ ι).1 - a.val * (axis₂ ι).1,
          (axis₁ ι).2.1 - a.val * (axis₂ ι).2.1,
          fun i => (axis₁ ι).2.2 i - a.val * (axis₂ ι).2.2 i) = 2 := by
      simp [gaugePow, axis₁, axis₂, a.property, Real.zero_rpow hp0.ne']
      norm_num
    simp only [hconst, ciInf_const]
  have hhalf : ((2 : ℝ) ^ (1 / p) / 2) ^ p = 2 * (1 / 2 : ℝ) ^ p := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_mul_cancel₀ hp0.ne',
      Real.rpow_one, one_div]
  have bound (a : Phase) (w : ℂ) : 1 - ‖w‖ ≤ ‖1 - a.val * w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (a.val * w)
    simpa [norm_mul, a.property] using h
  have hlow₁ : (1 - x) ^ p + y ^ p ≤ phaseDist p (axis₁ ι) z ^ p := by
    apply lower_bound hp0 _ _ (by positivity)
    intro a
    have hh := Real.rpow_le_rpow (sub_nonneg.mpr hx') (bound a z.1) hp0.le
    apply le_trans (add_le_add_left hh (y ^ p))
    unfold gaugePow
    simp only [axis₁, zero_sub, norm_neg, norm_mul, a.property, one_mul]
    exact le_add_of_nonneg_right (tail_nonneg p z.2.2)
  have hlow₂ : x ^ p + (1 - y) ^ p ≤ phaseDist p (axis₂ ι) z ^ p := by
    apply lower_bound hp0 _ _ (by positivity)
    intro a
    have hh := Real.rpow_le_rpow (sub_nonneg.mpr hy') (bound a z.2.1) hp0.le
    apply le_trans (add_le_add_right hh (x ^ p))
    unfold gaugePow
    simp only [axis₂, zero_sub, norm_neg, norm_mul, a.property, one_mul]
    exact le_add_of_nonneg_right (tail_nonneg p z.2.2)
  rw [haxes] at h₁ h₂
  have ht₁ := hlow₁.trans (Real.rpow_le_rpow (Real.rpow_nonneg (by
    apply le_ciInf
    intro a
    unfold gaugePow
    positivity) _) h₁ hp0.le)
  have ht₂ := hlow₂.trans (Real.rpow_le_rpow (Real.rpow_nonneg (by
    apply le_ciInf
    intro a
    unfold gaugePow
    positivity) _) h₂ hp0.le)
  rw [hhalf] at ht₁ ht₂
  obtain ⟨hxl, hxs⟩ := split_bound hp hx hx'
  obtain ⟨hyl, hys⟩ := split_bound hp hy hy'
  have he₁ : x = 1 / 2 := by
    by_contra h
    linarith [hxs h]
  have he₂ : y = 1 / 2 := by
    by_contra h
    linarith [hys h]
  have hsmall : (1 / 2 : ℝ) ^ q < 1 / 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hq
  have htail₁ : (∑ i, ‖z.2.2 i‖ ^ p) = 0 := by
    have hall : (1 - x) ^ p + y ^ p + (∑ i, ‖z.2.2 i‖ ^ p) ≤
        phaseDist p (axis₁ ι) z ^ p := by
      apply lower_bound hp0 _ _ (by positivity)
      intro a
      have hh := Real.rpow_le_rpow (sub_nonneg.mpr hx') (bound a z.1) hp0.le
      unfold gaugePow
      simp only [axis₁, zero_sub, norm_neg, norm_mul, a.property, one_mul]
      exact add_le_add_left (add_le_add_left hh _) _
    have hr := hall.trans (Real.rpow_le_rpow (Real.rpow_nonneg (by
      apply le_ciInf
      intro a
      unfold gaugePow
      positivity) _) h₁ hp0.le)
    rw [he₁, he₂, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf] at hr
    linarith [tail_nonneg p z.2.2]
  have ht (i : ι) : z.2.2 i = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (j : ι) _ => Real.rpow_nonneg (norm_nonneg (z.2.2 j)) p)).mp htail₁ i (Finset.mem_univ i)
    by_contra hn
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) p).ne' hi
  change x ^ q + y ^ q + (∑ i, ‖z.2.2 i‖ ^ q) = 1 at hz
  simp only [ht, norm_zero, Real.zero_rpow hq0.ne', Finset.sum_const_zero, add_zero, he₁, he₂] at hz
  linarith
