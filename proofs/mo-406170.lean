import OMAStatements.S_mo_406170

/- Crux: For every d : ℕ, A : Matrix (Fin d) (Fin d) ℝ,
   b : Space d → Space d, v w : Space d → ℝ, and c : ℝ,
   if 0 < c, Density v, Density w, ContDiff ℝ ∞ v, ContDiff ℝ ∞ w,
   Spatial A b v (fun x => c * (w x - v x)), and Spatial A b w (fun _ => 0),
   then Solves A b v
     (fun t x => Real.exp (-c * t) * v x + (1 - Real.exp (-c * t)) * w x). -/

open MeasureTheory Filter Topology
open scoped ContDiff
open OMA.S_mo_406170

private theorem spatial_linear {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {b : Space d → Space d} {v w h k : Space d → ℝ}
    (hv : Spatial A b v h) (hw : Spatial A b w k) (a e : ℝ) :
    Spatial A b (fun x => a * v x + e * w x) (fun x => a * h x + e * k x) := by
  obtain ⟨gv, qv, hgv, hqv, hsumv⟩ := hv
  obtain ⟨gw, qw, hgw, hqw, hsumw⟩ := hw
  let g : Space d → Space d := fun x i => a * gv x i + e * gw x i
  refine ⟨g, fun x i => a * qv x i + e * qw x i, ?_, ?_, ?_⟩
  · intro x i
    exact ((hgv x i).const_mul a).add ((hgw x i).const_mul e)
  · have hflux (i : Fin d) :
        flux A b (fun x => a * v x + e * w x) g i =
          fun x => a * flux A b v gv i x + e * flux A b w gw i x := by
      funext x
      have hsum :
          (∑ j, A i j * (a * gv x j + e * gw x j)) =
            a * (∑ j, A i j * gv x j) + e * (∑ j, A i j * gw x j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      simp only [flux, g, hsum]
      ring
    intro x i
    rw [hflux i]
    exact ((hqv x i).const_mul a).add ((hqw x i).const_mul e)
  · intro x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumv, hsumw]

private noncomputable def decay (c t : ℝ) : ℝ := Real.exp (-c * t)

private noncomputable def blend {d : ℕ} (c : ℝ) (v w : Space d → ℝ)
    (t : ℝ) (x : Space d) : ℝ :=
  decay c t * v x + (1 - decay c t) * w x

private theorem decay_zero (c : ℝ) : decay c 0 = 1 := by
  simp [decay]

private theorem decay_pos (c t : ℝ) : 0 < decay c t := Real.exp_pos _

private theorem decay_le_one {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : decay c t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht)

private theorem blend_zero {d : ℕ} (c : ℝ) (v w : Space d → ℝ) :
    blend c v w 0 = v := by
  funext x
  simp [blend, decay_zero]

private theorem decay_contDiff (c : ℝ) : ContDiff ℝ ∞ (decay c) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private theorem blend_solves {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {b : Space d → Space d} {v w : Space d → ℝ} {c : ℝ}
    (hc : 0 < c) (hv : Density v) (hw : Density w)
    (sv : ContDiff ℝ ∞ v) (sw : ContDiff ℝ ∞ w)
    (pv : Spatial A b v (fun x => c * (w x - v x))) (pw : Spatial A b w (fun _ => 0)) :
    Solves A b v (blend c v w) := by
  refine ⟨blend_zero c v w, ?_, ?_, ?_⟩
  · have hEq (t : ℝ) :
        (∫ x, |blend c v w t x - v x|) =
          |1 - decay c t| * (∫ x, |w x - v x|) := by
      calc
        (∫ x, |blend c v w t x - v x|) =
            ∫ x, |1 - decay c t| * |w x - v x| := by
          congr 1
          funext x
          rw [← abs_mul]
          congr 1
          unfold blend
          ring
        _ = _ := integral_const_mul _ _
    simp_rw [hEq]
    have hContinuous : Continuous (fun t => |1 - decay c t| * (∫ x, |w x - v x|)) :=
      ((continuous_const.sub (decay_contDiff c).continuous).abs).mul continuous_const
    simpa [decay_zero] using (hContinuous.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  · have hd : ContDiff ℝ ∞ (fun p : ℝ × Space d => decay c p.1) :=
      (decay_contDiff c).comp contDiff_fst
    exact ((hd.mul (sv.comp contDiff_snd)).add
      ((contDiff_const.sub hd).mul (sw.comp contDiff_snd))).contDiffOn
  · intro t ht
    have he : 0 ≤ 1 - decay c t := sub_nonneg.mpr (decay_le_one hc ht.le)
    have hiv : Integrable (fun x => decay c t * v x) := hv.2.1.const_mul _
    have hiw : Integrable (fun x => (1 - decay c t) * w x) := hw.2.1.const_mul _
    refine ⟨⟨?_, hiv.add hiw, ?_⟩, fun x => decay c t * (c * (w x - v x)), ?_, ?_⟩
    · intro x
      exact add_pos_of_pos_of_nonneg (mul_pos (decay_pos c t) (hv.1 x))
        (mul_nonneg he (hw.1 x).le)
    · change (∫ x, decay c t * v x + (1 - decay c t) * w x) = 1
      rw [integral_add hiv hiw, integral_const_mul, integral_const_mul, hv.2.2, hw.2.2]
      ring
    · change Spatial A b (fun x => decay c t * v x + (1 - decay c t) * w x) _
      simpa only [mul_zero, add_zero] using
        spatial_linear pv pw (decay c t) (1 - decay c t)
    · intro x
      have hd : HasDerivAt (decay c) (decay c t * -c) t :=
        (Real.hasDerivAt_exp (-c * t)).comp t (by
          simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-c))
      convert (hd.mul_const (v x)).add
        (((hasDerivAt_const t (1 : ℝ)).sub hd).mul_const (w x)) using 1 <;>
        first | rfl | ring

private theorem abs_log_le {a y b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hay : a ≤ y) (hyb : y ≤ b) : |Real.log y| ≤ |Real.log a| + |Real.log b| := by
  have hy := ha.trans_le hay
  rw [abs_le]
  constructor
  · have h := (Real.log_le_log_iff ha hy).mpr hay
    linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · have h := (Real.log_le_log_iff hy hb).mpr hyb
    linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

private theorem blend_entropy_bound {d : ℕ} {c : ℝ} {v w : Space d → ℝ}
    (hc : 0 < c) (hv : ∀ x, 0 < v x) (hw : ∀ x, 0 < w x)
    (t : ℝ) (ht : 0 ≤ t) (x : Space d) :
    ‖blend c v w t x * Real.log (blend c v w t x)‖ ≤
      (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|) := by
  have ha := (decay_pos c t).le
  have he := sub_nonneg.mpr (decay_le_one hc ht)
  have hmin : min (v x) (w x) ≤ blend c v w t x := by
    unfold blend
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr (min_le_left (v x) (w x))),
      mul_nonneg he (sub_nonneg.mpr (min_le_right (v x) (w x)))]
  have hmax : blend c v w t x ≤ max (v x) (w x) := by
    unfold blend
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr (le_max_left (v x) (w x))),
      mul_nonneg he (sub_nonneg.mpr (le_max_right (v x) (w x)))]
  have hp : 0 < blend c v w t x := (lt_min (hv x) (hw x)).trans_le hmin
  have hsum : blend c v w t x ≤ v x + w x :=
    hmax.trans (max_le (le_add_of_nonneg_right (hw x).le) (le_add_of_nonneg_left (hv x).le))
  have hlog : |Real.log (blend c v w t x)| ≤ |Real.log (v x)| + |Real.log (w x)| := by
    rcases le_total (v x) (w x) with h | h
    · exact abs_log_le (hv x) (hw x) (by simpa only [min_eq_left h] using hmin)
        (by simpa only [max_eq_right h] using hmax)
    · rw [add_comm]
      exact abs_log_le (hw x) (hv x) (by simpa only [min_eq_right h] using hmin)
        (by simpa only [max_eq_left h] using hmax)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  exact mul_le_mul hsum hlog (abs_nonneg _) (add_nonneg (hv x).le (hw x).le)

theorem OMA.solution : type_of% @OMA.S_mo_406170.main := by
  intro d A b v u hv sv hu unique test
  obtain ⟨c, w, hc, hw, sw, pv, pw, hint⟩ := test
  have hz := blend_solves hc hv hw sv sw pv pw
  have heq (t : ℝ) (ht : 0 ≤ t) : u t = blend c v w t := by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, hu.1, blend_zero]
    · exact unique _ hz t h
  let F : ℝ → Space d → ℝ := fun t x => blend c v w t x * Real.log (blend c v w t x)
  let bound : Space d → ℝ := fun x =>
    (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|)
  have hF (t : ℝ) : Continuous (F t) :=
    Real.continuous_mul_log.comp
      ((continuous_const.mul sv.continuous).add (continuous_const.mul sw.continuous))
  have hbound : Integrable bound := hint
  have hdom (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂volume, ‖F t x‖ ≤ bound x :=
    Eventually.of_forall (blend_entropy_bound hc hv.1 hw.1 t ht)
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  constructor
  · intro t ht
    rw [heq t ht]
    exact hbound.mono' (hF t).aestronglyMeasurable (hdom t ht)
  · have hlim : Tendsto (fun t => ∫ x, F t x) (𝓝[>] 0)
        (𝓝 (∫ x, v x * Real.log (v x))) := by
      apply tendsto_integral_filter_of_dominated_convergence bound
      · exact Eventually.of_forall (fun t => (hF t).aestronglyMeasurable)
      · exact htpos.mono (fun t ht => hdom t ht.le)
      · exact hbound
      · refine Eventually.of_forall fun x => ?_
        have hd := (decay_contDiff c).continuous
        have hx : Continuous (fun t => blend c v w t x) :=
          (hd.mul continuous_const).add ((continuous_const.sub hd).mul continuous_const)
        have hFx : Continuous (fun t => F t x) := Real.continuous_mul_log.comp hx
        have hpoint := (hFx.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
        simpa only [F, blend_zero] using hpoint
    refine hlim.congr' (htpos.mono fun t ht => ?_)
    simp only [heq t ht.le, F]
