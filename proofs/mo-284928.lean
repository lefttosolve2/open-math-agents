import OMAStatements.S_mo_284928
open OMA.S_mo_284928 Set Filter Topology

private noncomputable def cusp (z : ℝ) := min 1 (Real.sqrt z)

private lemma cusp_bound (x y : ℝ) : cusp x - cusp y ≤ Real.sqrt |x-y| := by
  have h : Real.sqrt x ≤ Real.sqrt y + Real.sqrt |x-y| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hy : y ≤ Real.sqrt y ^ 2 := by
      rcases le_total 0 y with h | h
      · exact (Real.sq_sqrt h).ge
      · exact h.trans (sq_nonneg _)
    nlinarith [Real.sq_sqrt (abs_nonneg (x-y)),
      le_abs_self (x-y), mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg |x-y|)]
  unfold cusp
  rcases le_total 1 (Real.sqrt y) with h' | h'
  · rw [min_eq_left h']
    linarith [min_le_left (1:ℝ) (Real.sqrt x), Real.sqrt_nonneg |x-y|]
  · rw [min_eq_right h']
    linarith [min_le_right (1:ℝ) (Real.sqrt x)]

private lemma cusp_holder {a : ℝ} (ha : 0 < a) (hb : a < 1/2)
    (x y d : ℝ) (hd : |x-y| ≤ d) : |cusp x - cusp y| ≤ d ^ a := by
  have h0 := (abs_nonneg _).trans hd
  rcases h0.eq_or_lt with hz | hz
  · subst d
    have he := sub_eq_zero.mp (abs_nonpos_iff.mp hd)
    simp [he, Real.zero_rpow ha.ne']
  have hh := cusp_bound y x
  rw [abs_sub_comm y x] at hh
  by_cases h : d ≤ 1
  · apply le_trans _ (Real.rpow_le_rpow_of_exponent_ge hz h hb.le)
    rw [← Real.sqrt_eq_rpow]
    apply le_trans _ (Real.sqrt_le_sqrt hd)
    exact abs_le.mpr ⟨by linarith, cusp_bound x y⟩
  · apply le_trans _ (Real.one_le_rpow (le_of_not_ge h) ha.le)
    unfold cusp
    have aux (z : ℝ) : 0 ≤ min 1 (Real.sqrt z) := by positivity
    exact abs_le.mpr ⟨by linarith [aux x, min_le_left (1:ℝ) (Real.sqrt y)],
      by linarith [aux y, min_le_left (1:ℝ) (Real.sqrt x)]⟩

private lemma small {p q δ : ℝ} (hp : q < p) (C : ℝ) (hd : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ C * (5*h)^p < h^q / 10 := by
  have ht : Tendsto (fun h : ℝ => C * 5^p * h^(p-q)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (p-q) (Or.inr (by linarith))).const_mul (C * 5^p)
    simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  have ev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < δ ∧ C * 5^p * h^(p-q) < 1/10 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
      ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/10 by norm_num))] with h h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨h, hh, hδ, hC⟩ := ev.exists
  refine ⟨h, hh, hδ, ?_⟩
  have he : h^(p-q) * h^q = h^p := by rw [← Real.rpow_add hh, sub_add_cancel]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hh.le, ← he]
  change C * 5^p * h^(p-q) < 1/10 at hC
  linarith [mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hh q)]

private noncomputable def base (t : ℝ) := 1 + cusp |t-1|

private lemma lift_rough {a : ℝ} (ha : 0 < a) (hb : a < 1/2) (g : ℝ → ℝ)
    (hg : Continuous g) (hh : Holder a (Icc 0 3) g) :
    let x := fun t => base t + g t
    Rough a x (fun s t => (x t - x s)^2 / 2) := by
  intro x
  obtain ⟨C,hC,h⟩ := hh
  have hx : ∀ s ∈ Icc (0:ℝ) 3, ∀ t ∈ Icc (0:ℝ) 3,
      |x t - x s| ≤ (1+C) * |t-s|^a := by
    intro s hs t ht
    have he := abs_abs_sub_abs_le (t-1) (s-1)
    rw [show t-1-(s-1) = t-s by ring] at he
    dsimp [x, base]
    rw [show 1 + cusp |t-1| + g t - (1 + cusp |s-1| + g s) =
      cusp |t-1| - cusp |s-1| + (g t - g s) by ring]
    apply (abs_add_le _ _).trans
    linarith [cusp_holder ha hb _ _ _ he, h s hs t ht]
  refine ⟨?_, ⟨_, by positivity, hx⟩, ?_, (1+C)^2/2, by positivity, ?_⟩
  · unfold x base cusp
    fun_prop
  · intros
    ring
  · intro s hs t ht
    rw [abs_of_nonneg (by positivity : 0 ≤ (x t - x s)^2 / 2),
      mul_comm (2:ℝ) a, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
    have he := pow_le_pow_left₀ (abs_nonneg _) (hx s hs t ht) 2
    rw [sq_abs, mul_pow] at he
    linarith

private lemma geometry (x : ℝ → ℝ) (hx : Continuous x)
    (he : EqOn x base (Icc 0 2)) (h : ℝ) (hh : 0 < h) (hm : h < 1/4) :
    let B := fun t => ∫ s in (0:ℝ)..t, x s
    let Y := fun t => cusp (B t - B 1)
    x (1+h) = x (1-h) ∧ x (1+4*h) - x (1+h) = Real.sqrt h ∧
    Y (1-h) = 0 ∧ Real.sqrt h ≤ Y (1+h) := by
  intro B Y
  have eval (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) : x t = 1 + Real.sqrt |t-1| := by
    rw [he ht]
    unfold base cusp
    rw [min_eq_right (Real.sqrt_le_one.mpr (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))]
  have inc (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 2) (hst : s ≤ t) : t-s ≤ B t - B s := by
    have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hst
      (continuous_const.intervalIntegrable s t) (hx.intervalIntegrable s t)
      (show ∀ u ∈ Icc s t, (1:ℝ) ≤ x u from by
        intro u hu
        rw [eval u ⟨hs.trans hu.1, hu.2.trans ht⟩]
        exact le_add_of_nonneg_right (Real.sqrt_nonneg _))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hi
    unfold B
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (hx.intervalIntegrable 0 s) (hx.intervalIntegrable s t)]
  have eh : x (1+h) = 1 + Real.sqrt h := by
    rw [eval _ ⟨by linarith, by linarith⟩, add_sub_cancel_left, abs_of_pos hh]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eh, eval _ ⟨by linarith, by linarith⟩, show 1-h-1 = -h by ring, abs_neg, abs_of_pos hh]
  · rw [eh, eval _ ⟨by linarith, by linarith⟩, add_sub_cancel_left,
      abs_of_pos (by positivity : 0 < 4*h), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
    ring
  · have hn : B (1-h) - B 1 ≤ 0 := by linarith [inc (1-h) 1 (by linarith) (by norm_num) (by linarith)]
    simp [Y, cusp, Real.sqrt_eq_zero_of_nonpos hn]
  · exact le_min (Real.sqrt_le_one.mpr (by linarith)) (Real.sqrt_le_sqrt
      (by linarith [inc 1 (1+h) (by norm_num) (by linarith) (by linarith)]))

-- The two symmetric points have identical driver values. Comparing their
-- increments to a third point cancels the leading second-level correction.
private lemma obstruction {a : ℝ} (ha : 1/3 < a) (x Y : ℝ → ℝ)
    (geo : ∀ h : ℝ, 0 < h → h < 1/4 →
      x (1+h) = x (1-h) ∧ x (1+4*h) - x (1+h) = Real.sqrt h ∧
      Y (1-h) = 0 ∧ Real.sqrt h ≤ Y (1+h)) :
    ¬ Controlled a x Y ∧ ¬ Expansion x Y (fun s t => (x t - x s)^2 / 2) := by
  constructor
  · rintro ⟨D, _, C, hC, err⟩
    obtain ⟨h, hh, hm, hc⟩ := small (p := 2*a) (q := 1/2) (by linarith) C
      (show (0:ℝ) < 1/4 by norm_num)
    obtain ⟨e, _, y, hy⟩ := geo h hh hm
    have he := err (1-h) ⟨by linarith, by linarith⟩ (1+h) ⟨by linarith, by linarith⟩ (by linarith)
    rw [e, y, sub_self, mul_zero, sub_zero, sub_zero] at he
    have hb := he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by linarith : 0 ≤ 1+h-(1-h)) (by linarith : 1+h-(1-h) ≤ 5*h) (by linarith : 0 ≤ 2*a)) hC)
    rw [← Real.sqrt_eq_rpow] at hc
    linarith [le_abs_self (Y (1+h)), Real.sqrt_pos.mpr hh]
  · rintro ⟨D,I,hD,p,C,hp,hC,err⟩
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
      (hD 1 ⟨by norm_num, by norm_num⟩) (1/4) (by norm_num)
    obtain ⟨h, hh, hm', hc⟩ := small hp C (lt_min hδ (show (0:ℝ) < 1/4 by norm_num))
    rw [Real.rpow_one] at hc
    obtain ⟨hl,hm⟩ := lt_min_iff.mp hm'
    obtain ⟨e, ex, y, hy⟩ := geo h hh hm
    have hu : 1-h ∈ Icc (0:ℝ) 3 := ⟨by linarith, by linarith⟩
    have hv : 1+h ∈ Icc (0:ℝ) 3 := ⟨by linarith, by linarith⟩
    have hw : 1+4*h ∈ Icc (0:ℝ) 3 := ⟨by linarith, by linarith⟩
    have du := hd hu (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have dv := hd hv (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at du dv
    have de : (D (1-h) - D (1+h))*h < h/2 := by
      linarith [mul_lt_mul_of_pos_right
        (show D (1-h) - D (1+h) < 1/2 by linarith [du.2, dv.1]) hh]
    have bound (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 3) (ht : t ∈ Icc (0:ℝ) 3)
        (hst : s < t) (hst' : t-s ≤ 5*h) :=
      abs_lt.mp ((err s hs t ht hst).trans_lt ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr hst.le) hst' (by linarith : 0 ≤ p)) hC).trans_lt hc))
    have uv := bound _ _ hu hv (by linarith) (by linarith)
    have vw := bound _ _ hv hw (by linarith) (by linarith)
    have uw := bound _ _ hu hw (by linarith) (by linarith)
    dsimp only at uv vw uw
    rw [e, sub_self] at uv
    rw [ex, Real.sq_sqrt hh.le] at vw
    rw [← e, ex, Real.sq_sqrt hh.le, y] at uw
    have lower := mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg h)
    rw [← pow_two, Real.sq_sqrt hh.le] at lower
    linarith only [uv.1, uv.2, vw.1, vw.2, uw.1, uw.2, lower, de, hh]

theorem OMA.solution : type_of% @OMA.S_mo_284928.main := by
  intro a ha hb
  let c := ∫ s in (0:ℝ)..1, base s
  refine ⟨base, fun z => cusp (z-c), ?_⟩
  intro g hg hh hz x A B Y
  have he : EqOn x base (Icc 0 2) := by
    intro t ht
    simp [x, hz t ht]
  have hc : B 1 = c := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact he.mono (Icc_subset_Icc_right (by norm_num))
  refine ⟨lift_rough (by linarith) hb g hg hh, ?_, ?_⟩
  · intro β hβ hβ'
    refine ⟨1, by norm_num, ?_⟩
    intro s _ t _
    rw [one_mul]
    apply cusp_holder hβ hβ'
    rw [sub_sub_sub_cancel_right]
  · apply obstruction ha
    intro h h0 hm
    have hx : Continuous x := by unfold x base cusp; fun_prop
    have hf := geometry x hx he h h0 hm
    change x (1+h) = x (1-h) ∧ x (1+4*h) - x (1+h) = Real.sqrt h ∧
      cusp (B (1-h) - c) = 0 ∧ Real.sqrt h ≤ cusp (B (1+h) - c)
    rw [← hc]
    exact hf
