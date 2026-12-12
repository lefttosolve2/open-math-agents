import OMAStatements.S_mo_406170

open OMA.S_mo_406170
open MeasureTheory Filter Topology
open scoped ContDiff

namespace OMA.P_mo_406170

private theorem spatial_mix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {b : Space d → Space d}
    {v w hv hw : Space d → ℝ} (a k : ℝ) (pv : Spatial A b v hv) (pw : Spatial A b w hw) :
    Spatial A b (fun x => a * v x + k * w x) (fun x => a * hv x + k * hw x) := by
  obtain ⟨gv, qv, dgv, dqv, sv⟩ := pv
  obtain ⟨gw, qw, dgw, dqw, sw⟩ := pw
  refine ⟨fun x i => a * gv x i + k * gw x i, fun x i => a * qv x i + k * qw x i, ?_, ?_, ?_⟩
  · intro x i
    exact (HasDerivAt.const_mul a (dgv x i)).add (HasDerivAt.const_mul k (dgw x i))
  · have hf (i : Fin d) :
        flux A b (fun x => a * v x + k * w x) (fun x j => a * gv x j + k * gw x j) i =
          fun x => a * flux A b v gv i x + k * flux A b w gw i x := by
      funext x
      simp only [flux]
      have hs : (∑ j, A i j * (a * gv x j + k * gw x j)) =
          a * (∑ j, A i j * gv x j) + k * (∑ j, A i j * gw x j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hs]
      ring
    intro x i
    rw [hf]
    exact (HasDerivAt.const_mul a (dqv x i)).add (HasDerivAt.const_mul k (dqw x i))
  · intro x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sv, sw]

end OMA.P_mo_406170

open OMA.P_mo_406170

theorem OMA.solution : type_of% @OMA.S_mo_406170.main := by
  intro d A b v u hv sv hu unique test
  obtain ⟨c, w, hc, hw, sw, pv, pw, hbound⟩ := test
  let a (t : ℝ) := Real.exp (-c * t)
  let z (t : ℝ) (x : Space d) := a t * v x + (1 - a t) * w x
  have a0 : a 0 = 1 := by simp [a]
  have z0 : z 0 = v := by ext x; simp [z, a0]
  have apos (t : ℝ) : 0 < a t := Real.exp_pos _
  have ale (t : ℝ) (ht : 0 ≤ t) : a t ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht)
  have da (t : ℝ) : HasDerivAt a (a t * -c) t :=
    (HasDerivAt.const_mul (-c) (hasDerivAt_id t)).exp.congr_deriv (by simp [a])
  have sa : ContDiff ℝ ∞ a := (contDiff_const.mul contDiff_id).exp
  have sz : ContDiff ℝ ∞ (fun p : ℝ × Space d => z p.1 p.2) :=
    ((sa.comp contDiff_fst).mul (sv.comp contDiff_snd)).add
      ((contDiff_const.sub (sa.comp contDiff_fst)).mul (sw.comp contDiff_snd))
  have zpos (t : ℝ) (ht : 0 ≤ t) (x : Space d) : 0 < z t x :=
    add_pos_of_pos_of_nonneg (mul_pos (apos t) (hv.1 x))
      (mul_nonneg (sub_nonneg.mpr (ale t ht)) (hw.1 x).le)
  have zcont (t : ℝ) : Continuous (z t) :=
    (continuous_const.mul sv.continuous).add (continuous_const.mul sw.continuous)
  have trace : Tendsto (fun t => ∫ x, |z t x - v x|) (𝓝[>] 0) (𝓝 0) := by
    have heq (t : ℝ) : (∫ x, |z t x - v x|) = |1 - a t| * (∫ x, |w x - v x|) := by
      calc
        _ = ∫ x, |(1 - a t) * (w x - v x)| := by
          congr 1
          funext x
          congr 1
          dsimp [z]
          ring
        _ = _ := by simp_rw [abs_mul, integral_const_mul]
    simp_rw [heq]
    have h : Continuous (fun t => |1 - a t| * (∫ x, |w x - v x|)) :=
      (continuous_const.sub sa.continuous).abs.mul continuous_const
    simpa [a0] using ((h.continuousAt (x := (0 : ℝ))).continuousWithinAt
      (s := Set.Ioi (0 : ℝ))).tendsto
  have hz : Solves A b v z := by
    refine ⟨z0, trace, sz.contDiffOn, fun t ht => ⟨?_, ?_⟩⟩
    · refine ⟨zpos t ht.le, (hv.2.1.const_mul (a t)).add (hw.2.1.const_mul (1 - a t)), ?_⟩
      change (∫ x, a t * v x + (1 - a t) * w x) = 1
      rw [integral_add (hv.2.1.const_mul (a t)) (hw.2.1.const_mul (1 - a t)),
        integral_const_mul, integral_const_mul, hv.2.2, hw.2.2]
      ring
    · refine ⟨fun x => a t * (c * (w x - v x)) + (1 - a t) * 0,
        spatial_mix (a t) (1 - a t) pv pw, ?_⟩
      intro x
      exact (((da t).mul_const (v x)).add (((da t).const_sub 1).mul_const (w x))).congr_deriv
        (by ring)
  have uz (t : ℝ) (ht : 0 ≤ t) : u t = z t := by
    rcases ht.eq_or_lt with he | hp
    · subst t
      exact hu.1.trans z0.symm
    · exact unique z hz t hp
  let B (x : Space d) := (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|)
  have bound (t : ℝ) (ht : 0 ≤ t) (x : Space d) :
      ‖z t x * Real.log (z t x)‖ ≤ B x := by
    have hk := sub_nonneg.mpr (ale t ht)
    have ha := (apos t).le
    have hp := zpos t ht x
    have hvx := (hv.1 x).le
    have hwx := (hw.1 x).le
    have hlog : |Real.log (z t x)| ≤ |Real.log (v x)| + |Real.log (w x)| := by
      rcases le_total (v x) (w x) with h | h
      · have hl : v x ≤ z t x := by dsimp [z]; nlinarith [mul_nonneg hk (sub_nonneg.mpr h)]
        have hr : z t x ≤ w x := by dsimp [z]; nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
        have hl' := Real.log_le_log (hv.1 x) hl
        have hr' := Real.log_le_log hp hr
        exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (v x)), abs_nonneg (Real.log (w x))],
          by linarith [le_abs_self (Real.log (w x)), abs_nonneg (Real.log (v x))]⟩
      · have hl : w x ≤ z t x := by dsimp [z]; nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
        have hr : z t x ≤ v x := by dsimp [z]; nlinarith [mul_nonneg hk (sub_nonneg.mpr h)]
        have hl' := Real.log_le_log (hw.1 x) hl
        have hr' := Real.log_le_log hp hr
        exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (w x)), abs_nonneg (Real.log (v x))],
          by linarith [le_abs_self (Real.log (v x)), abs_nonneg (Real.log (w x))]⟩
    have hsum : z t x ≤ v x + w x := by
      dsimp [z]
      nlinarith [mul_nonneg hk hvx, mul_nonneg ha hwx]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    exact mul_le_mul hsum hlog (abs_nonneg _) (add_nonneg hvx hwx)
  have hm (t : ℝ) (ht : 0 ≤ t) :
      AEStronglyMeasurable (fun x => z t x * Real.log (z t x)) volume :=
    ((zcont t).mul ((zcont t).log (fun x => (zpos t ht x).ne'))).aestronglyMeasurable
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [uz t ht]
    exact hbound.mono' (hm t ht) (Eventually.of_forall (bound t ht))
  · have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hzlim : Tendsto (fun t => ∫ x, z t x * Real.log (z t x)) (𝓝[>] 0)
        (𝓝 (∫ x, v x * Real.log (v x))) := by
      apply tendsto_integral_filter_of_dominated_convergence B
        (hpos.mono fun t ht => hm t ht.le)
        (hpos.mono fun t ht => Eventually.of_forall (bound t ht.le)) hbound
      apply Eventually.of_forall
      intro x
      have hx : Continuous (fun t => z t x) :=
        (sa.continuous.mul continuous_const).add
          ((continuous_const.sub sa.continuous).mul continuous_const)
      have hx0 : z 0 x ≠ 0 := by rw [z0]; exact (hv.1 x).ne'
      have hl : ContinuousAt (fun t => z t x * Real.log (z t x)) 0 :=
        hx.continuousAt.mul (hx.continuousAt.log hx0)
      simpa only [z0] using (hl.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
    refine hzlim.congr' (hpos.mono fun t ht => ?_)
    dsimp only
    rw [uz t ht.le]
