import OMAStatements.S_mo_461964
import Mathlib

namespace OMA.W208

open Set MeasureTheory Filter

theorem ac_dom {X Y1 Y2 : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y1]
    [PseudoMetricSpace Y2] {g : ℝ → X} {h1 : ℝ → Y1} {h2 : ℝ → Y2} {a b : ℝ} (C : ℝ)
    (hh1 : AbsolutelyContinuousOnInterval h1 a b) (hh2 : AbsolutelyContinuousOnInterval h2 a b)
    (hd : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
      dist (g x) (g y) ≤ C * dist (h1 x) (h1 y) + C * dist (h2 x) (h2 y)) :
    AbsolutelyContinuousOnInterval g a b := by
  unfold AbsolutelyContinuousOnInterval at hh1 hh2 ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using (hh1.const_mul C).add (hh2.const_mul C))
  · exact Filter.Eventually.of_forall <| fun _ ↦ Finset.sum_nonneg (fun i hi ↦ dist_nonneg)
  rw [eventually_inf_principal]
  filter_upwards with (n, I) hnI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  simp only [AbsolutelyContinuousOnInterval.disjWithin, mem_ofPred_eq] at hnI
  exact hd _ (hnI.left i hi).1 _ (hnI.left i hi).2

theorem ac_prim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b c : ℝ}
    (h : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ v in c..x, f v) a b := by
  have hN := h.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  refine ac_dom 1 hN hN ?_
  intro x hx y hy
  have hix : IntervalIntegrable f volume c x := h.mono_set (uIcc_subset_uIcc hc hx)
  have hiy : IntervalIntegrable f volume c y := h.mono_set (uIcc_subset_uIcc hc hy)
  have e1 : dist (∫ v in c..x, f v) (∫ v in c..y, f v) = ‖∫ v in x..y, f v‖ := by
    rw [dist_eq_norm, ← norm_neg, neg_sub, intervalIntegral.integral_interval_sub_left hiy hix]
  have e2 : dist (∫ v in c..x, ‖f v‖) (∫ v in c..y, ‖f v‖) = |∫ v in x..y, ‖f v‖| := by
    rw [Real.dist_eq, ← abs_neg, neg_sub,
      intervalIntegral.integral_interval_sub_left hiy.norm hix.norm]
  rw [e1, e2]
  have := intervalIntegral.norm_integral_le_abs_integral_norm (f := f) (a := x) (b := y)
    (μ := volume)
  have h0 : 0 ≤ |∫ v in x..y, ‖f v‖| := abs_nonneg _
  linarith

theorem key {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : E →L[ℝ] E →L[ℝ] G) (T : ℝ) (hT : 0 < T) (a b : E) (du dv : ℝ → E)
    (hdu : MemLp du 2 (volume.restrict (Ioc 0 T))) (hdv : MemLp dv 2 (volume.restrict (Ioc 0 T))) :
    OMA.S_mo_461964.IsPrimitive T
      (fun t ↦ B (OMA.S_mo_461964.primitive a du t) (OMA.S_mo_461964.primitive b dv t))
      (fun t ↦ B (du t) (OMA.S_mo_461964.primitive b dv t) +
        B (OMA.S_mo_461964.primitive a du t) (dv t)) ∧
    (∫ t in 0..T, B (du t) (OMA.S_mo_461964.primitive b dv t)) =
      B (OMA.S_mo_461964.primitive a du T) (OMA.S_mo_461964.primitive b dv T) -
      B (OMA.S_mo_461964.primitive a du 0) (OMA.S_mo_461964.primitive b dv 0) -
      ∫ t in 0..T, B (OMA.S_mo_461964.primitive a du t) (dv t) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  set u := OMA.S_mo_461964.primitive a du with hu
  set v := OMA.S_mo_461964.primitive b dv with hv
  have hu' : ∀ t, u t = a + ∫ s in 0..t, du s := fun t => rfl
  have hv' : ∀ t, v t = b + ∫ s in 0..t, dv s := fun t => rfl
  have hIcc : uIcc 0 T = Icc 0 T := uIcc_of_le hT.le
  have iu : IntervalIntegrable du volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact hdu.integrable one_le_two
  have iv : IntervalIntegrable dv volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact hdv.integrable one_le_two
  have hcu : ContinuousOn u (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff' (μ := volume)).1 iu)
    rw [hIcc] at this
    exact continuousOn_const.add this
  have hcv : ContinuousOn v (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff' (μ := volume)).1 iv)
    rw [hIcc] at this
    exact continuousOn_const.add this
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hcu
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hcv
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu 0 h0T)
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0 h0T)
  have amu : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) :=
    (hcu.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have amv : AEStronglyMeasurable v (volume.restrict (Ioc 0 T)) :=
    (hcv.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have m1 : MemLp (fun t => B (du t) (v t)) 2 (volume.restrict (Ioc 0 T)) := by
    refine (hdu.const_smul (‖B‖ * Mv)).of_le (B.aestronglyMeasurable_comp₂ hdu.1 amv) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖B (du t) (v t)‖ ≤ ‖B‖ * ‖du t‖ * ‖v t‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖du t‖ * Mv := by gcongr; exact hMv t (Ioc_subset_Icc_self ht)
      _ = ‖B‖ * Mv * ‖du t‖ := by ring
  have m2 : MemLp (fun t => B (u t) (dv t)) 2 (volume.restrict (Ioc 0 T)) := by
    refine (hdv.const_smul (‖B‖ * Mu)).of_le (B.aestronglyMeasurable_comp₂ amu hdv.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖B (u t) (dv t)‖ ≤ ‖B‖ * ‖u t‖ * ‖dv t‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * Mu * ‖dv t‖ := by gcongr; exact hMu t (Ioc_subset_Icc_self ht)
  have i1 : IntervalIntegrable (fun t => B (du t) (v t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact m1.integrable one_le_two
  have i2 : IntervalIntegrable (fun t => B (u t) (dv t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact m2.integrable one_le_two
  set φ := fun t => B (du t) (v t) + B (u t) (dv t) with hφ
  have iφ : IntervalIntegrable φ volume 0 T := i1.add i2
  -- absolute continuity
  have acI : ∀ f : ℝ → E, IntervalIntegrable f volume 0 T → ∀ c : E,
      AbsolutelyContinuousOnInterval (fun t => c + ∫ s in 0..t, f s) 0 T := by
    intro f hf c
    have h := ac_prim hf (left_mem_uIcc (a := (0:ℝ)) (b := T))
    refine ac_dom 1 h h ?_
    intro x _ y _
    rw [dist_add_left]
    have := dist_nonneg (x := ∫ s in 0..x, f s) (y := ∫ s in 0..y, f s)
    linarith
  have acu : AbsolutelyContinuousOnInterval u 0 T := acI du iu a
  have acv : AbsolutelyContinuousOnInterval v 0 T := acI dv iv b
  have acB : AbsolutelyContinuousOnInterval (fun t => B (u t) (v t)) 0 T := by
    refine ac_dom (‖B‖ * (Mu + Mv)) acu acv ?_
    intro x hx y hy
    rw [hIcc] at hx hy
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have e : B (u x) (v x) - B (u y) (v y) = B (u x - u y) (v x) + B (u y) (v x - v y) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel_nf
    rw [e]
    have b1 : ‖B (u x - u y) (v x)‖ ≤ ‖B‖ * ‖u x - u y‖ * Mv := by
      calc _ ≤ ‖B‖ * ‖u x - u y‖ * ‖v x‖ := B.le_opNorm₂ _ _
        _ ≤ _ := by gcongr; exact hMv x hx
    have b2 : ‖B (u y) (v x - v y)‖ ≤ ‖B‖ * Mu * ‖v x - v y‖ := by
      calc _ ≤ ‖B‖ * ‖u y‖ * ‖v x - v y‖ := B.le_opNorm₂ _ _
        _ ≤ _ := by gcongr; exact hMu y hy
    have n1 := norm_nonneg (u x - u y)
    have n2 := norm_nonneg (v x - v y)
    have nB := norm_nonneg B
    have := norm_add_le (B (u x - u y) (v x)) (B (u y) (v x - v y))
    nlinarith [mul_nonneg nB n1, mul_nonneg nB n2, mul_nonneg (mul_nonneg nB n1) hMu0,
      mul_nonneg (mul_nonneg nB n2) hMv0]
  have acP : AbsolutelyContinuousOnInterval (fun t => ∫ s in 0..t, φ s) 0 T :=
    ac_prim iφ (left_mem_uIcc (a := (0:ℝ)) (b := T))
  set g := fun t => B (u t) (v t) - ∫ s in 0..t, φ s with hg
  have acg : AbsolutelyContinuousOnInterval g 0 T := acB.sub acP
  have hder : ∀ᵐ x, x ∈ uIcc 0 T → HasDerivAt g 0 x := by
    filter_upwards [iu.ae_hasDerivAt_integral, iv.ae_hasDerivAt_integral,
      iφ.ae_hasDerivAt_integral] with x h1 h2 h3 hx
    have du' : HasDerivAt u (du x) x := (h1 hx 0 left_mem_uIcc).const_add a
    have dv' : HasDerivAt v (dv x) x := (h2 hx 0 left_mem_uIcc).const_add b
    have := (B.hasDerivAt_of_bilinear (fun _ => du') (fun _ => dv')).sub (h3 hx 0 left_mem_uIcc)
    rw [show (B (u x)) (dv x) + (B (du x)) (v x) - φ x = 0 by simp only [hφ]; abel] at this
    exact this
  obtain ⟨C0, hC⟩ := acg.const_of_ae_hasDerivAt_zero hder
  have hprim : ∀ t ∈ Icc 0 T, B (u t) (v t) = B (u 0) (v 0) + ∫ s in 0..t, φ s := by
    intro t ht
    have e1 := hC t (hIcc ▸ ht)
    have e0 := hC 0 (hIcc ▸ h0T)
    simp only [hg, intervalIntegral.integral_same, sub_zero] at e1 e0
    rw [e0, ← e1]
    abel
  refine ⟨⟨m1.add m2, fun t ht => hprim t ht⟩, ?_⟩
  have hT' := hprim T ⟨hT.le, le_rfl⟩
  rw [hφ, intervalIntegral.integral_add i1 i2] at hT'
  rw [hT']
  abel

end OMA.W208

open OMA.W208 in
theorem OMA.solution : type_of% @OMA.S_mo_461964.main := by
  intro n Ω hΩ T hT a b du dv hdu hdv
  exact key _ T hT a b du dv hdu hdv
