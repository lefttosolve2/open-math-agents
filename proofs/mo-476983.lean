import OMAStatements.S_mo_476983

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace OMA.S_mo_476983

private theorem dyadic_pos (j : ℕ) : 0 < dyadic j := by unfold dyadic; positivity

private theorem dyadic_le_one (j : ℕ) : dyadic j ≤ 1 := by
  unfold dyadic
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem half_pos : 0 < ENNReal.ofReal (1 / 2) :=
  ENNReal.ofReal_pos.mpr (by norm_num)

private theorem half_lt_one : ENNReal.ofReal (1 / 2) < 1 := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

private theorem dyadic_rpow (r : ℝ) (j : ℕ) :
    ENNReal.ofReal (dyadic j) ^ r = (ENNReal.ofReal (1 / 2) ^ r) ^ j := by
  rw [dyadic, ENNReal.ofReal_pow (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]

private theorem enn_mul_le {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by
  gcongr

private theorem finite_scales {q : ℝ≥0∞} (hq : 1 ≤ q) {s a : ℝ}
    (hs : s < a ∨ (s = a ∧ q = ∞)) {C : ℝ≥0∞} (hC : C < ∞)
    (u : ℕ → ℝ≥0∞)
    (hu : ∀ j, u j ≤ C * ENNReal.ofReal (dyadic j) ^ (a - s)) :
    (if q = ∞ then (⨆ j, u j) < ∞ else (∑' j, u j ^ q.toReal) < ∞) := by
  by_cases ht : q = ∞
  · rw [if_pos ht]
    refine (iSup_le fun j => (hu j).trans ?_).trans_lt hC
    have hex : 0 ≤ a - s := sub_nonneg.mpr (hs.elim le_of_lt fun h => h.1.le)
    have hx : ENNReal.ofReal (dyadic j) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (dyadic_le_one j)
    simpa only [mul_one] using enn_mul_le (ENNReal.rpow_le_one hx hex) C
  · rw [if_neg ht]
    have hr : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq)) ht
    have hex : 0 < a - s := sub_pos.mpr (hs.resolve_right fun h => ht h.2)
    let b : ℝ≥0∞ := ENNReal.ofReal (1 / 2) ^ ((a - s) * q.toReal)
    have hb : b < 1 := ENNReal.rpow_lt_one half_lt_one (mul_pos hex hr)
    have hterm (j : ℕ) : u j ^ q.toReal ≤ C ^ q.toReal * b ^ j := by
      refine (ENNReal.rpow_le_rpow (hu j) hr.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, dyadic_rpow]
    refine (ENNReal.tsum_le_tsum hterm).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hr.le hC.ne)
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hb))

private theorem necessary_scales {q : ℝ≥0∞} (hq : 1 ≤ q) {s a : ℝ} {C : ℝ≥0∞}
    (hC : 0 < C) (hCt : C < ∞) (u : ℕ → ℝ≥0∞) (J : ℕ)
    (hu : ∀ j ≥ J, C * ENNReal.ofReal (dyadic j) ^ (a - s) ≤ u j)
    (hf : if q = ∞ then (⨆ j, u j) < ∞ else (∑' j, u j ^ q.toReal) < ∞) :
    s < a ∨ (s = a ∧ q = ∞) := by
  by_cases hsa : s < a
  · exact Or.inl hsa
  right
  have hle (j : ℕ) (hj : J ≤ j) : C ≤ u j := by
    have hx : ENNReal.ofReal (dyadic j) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal (dyadic_le_one j)
    calc
      C = C * 1 := (mul_one _).symm
      _ ≤ C * ENNReal.ofReal (dyadic j) ^ (a - s) :=
        enn_mul_le (by
          simpa only [ENNReal.rpow_zero] using ENNReal.rpow_le_rpow_of_exponent_ge hx
            (sub_nonpos.mpr (le_of_not_gt hsa))) C
      _ ≤ u j := hu j hj
  have ht : q = ∞ := by
    by_contra hq'
    rw [if_neg hq'] at hf
    have hr : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq)) hq'
    have H := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hf.ne
    have hpos : 0 < C ^ q.toReal := ENNReal.rpow_pos hC hCt.ne
    have hev := H.eventually (gt_mem_nhds hpos)
    obtain ⟨j, hj⟩ := (hev.and (eventually_ge_atTop J)).exists
    exact (not_lt_of_ge (ENNReal.rpow_le_rpow (hle j hj.2) hr.le)) hj.1
  refine ⟨le_antisymm ?_ (le_of_not_gt hsa), ht⟩
  by_contra h
  have hr : a - s < 0 := sub_neg.mpr (lt_of_not_ge h)
  let b : ℝ≥0∞ := ENNReal.ofReal (1 / 2) ^ (a - s)
  have hb : 1 < b := ENNReal.one_lt_rpow_of_pos_of_lt_one_of_neg half_pos half_lt_one hr
  rw [if_pos ht] at hf
  have htend : Tendsto (fun j : ℕ => b ^ j) atTop (𝓝 ∞) := by
    have hbt : b ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg' half_pos ENNReal.ofReal_ne_top
    have hb' : 1 < b.toNNReal := by
      apply ENNReal.coe_lt_coe.mp
      simpa only [ENNReal.coe_one, ENNReal.coe_toNNReal hbt] using hb
    have H := ENNReal.tendsto_coe_nhds_top.mpr (tendsto_pow_atTop_atTop_of_one_lt hb')
    simpa [ENNReal.coe_toNNReal hbt] using H
  have hCJ : C * b ^ J ≠ 0 :=
    (ENNReal.mul_pos hC.ne' (ENNReal.pow_pos (zero_lt_one.trans hb) _).ne').ne'
  have H := ENNReal.Tendsto.const_mul (a := C * b ^ J) htend (Or.inl (by simp : (∞ : ℝ≥0∞) ≠ 0))
  rw [ENNReal.mul_top hCJ] at H
  have hge (j : ℕ) : (C * b ^ J) * b ^ j ≤ ⨆ i, u i := by
    apply le_trans _ (le_iSup u (J + j))
    simpa only [dyadic_rpow, pow_add, mul_assoc] using hu (J + j) (Nat.le_add_right J j)
  exact (not_le_of_gt hf) (le_of_tendsto' H hge)

private theorem affine_add {d : ℕ} (a : Space d →ᵃ[ℝ] ℝ) (x y : Space d) :
    a (x + y) = a x + a.linear y := by
  simpa [add_comm] using a.map_vadd x y

private theorem affine_line {d : ℕ} (a : Space d →ᵃ[ℝ] ℝ) (x h : Space d) (t : ℝ) :
    a (x + t • h) = a x + t * a.linear h := by
  rw [affine_add, map_smul, smul_eq_mul]

private theorem selection_lipschitz {d : ℕ} {f : Space d → ℝ} (hf : PiecewiseAffine f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x h, |f (x + h) - f x| ≤ L * ‖h‖ := by
  classical
  obtain ⟨hc, S, hS⟩ := hf
  let K (a : Space d →ᵃ[ℝ] ℝ) : ℝ := ‖a.linear.toContinuousLinearMap‖
  refine ⟨∑ a ∈ S, 2 * K a, Finset.sum_nonneg (fun _ _ => by dsimp [K]; positivity), ?_⟩
  intro x h
  let F (t : ℝ) := f (x + t • h)
  have hF : Continuous F := hc.comp (continuous_const.add (continuous_id.smul continuous_const))
  let I (a : Space d →ᵃ[ℝ] ℝ) := Icc (a x - K a * ‖h‖) (a x + K a * ‖h‖)
  have hcover : F '' Icc (0 : ℝ) 1 ⊆ ⋃ a ∈ S, I a := by
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨a, ha, hval⟩ := hS (x + t • h)
    apply mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    have hb : |a.linear h| ≤ K a * ‖h‖ :=
      a.linear.toContinuousLinearMap.le_opNorm h
    have ht' : |t * a.linear h| ≤ K a * ‖h‖ := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (by simpa using hb)
    rw [show F t = a (x + t • h) from hval, affine_line]
    dsimp [I]
    have hh := abs_le.mp ht'
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hI : Icc (min (F 0) (F 1)) (max (F 0) (F 1)) ⊆ F '' Icc (0 : ℝ) 1 := by
    have hcon := ((isPreconnected_Icc : IsPreconnected (Icc (0 : ℝ) 1)).image F
      hF.continuousOn).ordConnected
    have h0 : F 0 ∈ F '' Icc (0 : ℝ) 1 := mem_image_of_mem _ (by norm_num)
    have h1 : F 1 ∈ F '' Icc (0 : ℝ) 1 := mem_image_of_mem _ (by norm_num)
    exact hcon.out (min_rec' (fun a => a ∈ F '' Icc (0 : ℝ) 1) h0 h1)
      (max_rec' (fun a => a ∈ F '' Icc (0 : ℝ) 1) h0 h1)
  have hm : volume (Icc (min (F 0) (F 1)) (max (F 0) (F 1))) ≤
      ∑ a ∈ S, volume (I a) :=
    (measure_mono (hI.trans hcover)).trans (measure_biUnion_finset_le S I)
  have he (a : Space d →ᵃ[ℝ] ℝ) : volume (I a) = ENNReal.ofReal (2 * K a * ‖h‖) := by
    rw [show volume (I a) = _ from Real.volume_Icc]
    congr 1
    ring
  simp only [Real.volume_Icc, max_sub_min_eq_abs, he] at hm
  rw [← ENNReal.ofReal_sum_of_nonneg (s := S) (f := fun a => 2 * K a * ‖h‖)
    (fun a _ => by dsimp [K]; positivity), ← Finset.sum_mul] at hm
  have hnonneg : 0 ≤ (∑ a ∈ S, 2 * K a) * ‖h‖ := by
    refine mul_nonneg (Finset.sum_nonneg fun a _ => ?_) (norm_nonneg _)
    dsimp [K]
    positivity
  have ha := (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hm
  simpa [F, abs_sub_comm] using ha

private theorem iter_difference_bound {d : ℕ} {f : Space d → ℝ} {L : ℝ}
    (hL : ∀ x h, |f (x + h) - f x| ≤ L * ‖h‖) (h : Space d) (m : ℕ) :
    ∀ x, |(fwdDiff h)^[m + 1] f x| ≤ (2 : ℝ) ^ m * (L * ‖h‖) := by
  induction m with
  | zero => simpa [fwdDiff] using fun x => hL x h
  | succ m ih =>
    intro x
    rw [Function.iterate_succ_apply', fwdDiff]
    calc
      _ ≤ |(fwdDiff h)^[m + 1] f (x + h)| + |(fwdDiff h)^[m + 1] f x| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le ((fwdDiff h)^[m + 1] f (x + h)) ((fwdDiff h)^[m + 1] f x)
      _ ≤ _ := (add_le_add (ih (x + h)) (ih x)).trans_eq (by rw [pow_succ]; ring)

private theorem diff_congr_samples {d : ℕ} {f g : Space d → ℝ} (h x : Space d)
    (k : ℕ) (hfg : ∀ j ≤ k, f (x + j • h) = g (x + j • h)) :
    (fwdDiff h)^[k] f x = (fwdDiff h)^[k] g x := by
  simp only [fwdDiff_iter_eq_sum_shift]
  exact Finset.sum_congr rfl fun j hj => by rw [hfg j (by simpa using hj)]

private theorem affine_diff_zero {d : ℕ} (a : Space d →ᵃ[ℝ] ℝ) (h : Space d) (m : ℕ) :
    (fwdDiff h)^[m + 2] a = 0 := by
  have H : fwdDiff h a = fun _ => a.linear h := by
    funext x
    simp [fwdDiff, affine_add]
  have H₂ : (fwdDiff h)^[2] a = 0 := by
    change fwdDiff h (fwdDiff h a) = 0
    rw [H, fwdDiff_const]
    rfl
  rw [Function.iterate_add_apply, H₂]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext x
    simp [fwdDiff]

private theorem eq_affine_along_segment {d : ℕ} {f : Space d → ℝ}
    (hc : Continuous f) (S : Finset (Space d →ᵃ[ℝ] ℝ))
    (hS : ∀ x, ∃ a ∈ S, f x = a x) (x h : Space d) {a : Space d →ᵃ[ℝ] ℝ}
    (ha : f x = a x) {k : ℝ} (hk : 0 ≤ k)
    (hcross : ∀ b ∈ S, ∀ t ∈ Icc (0 : ℝ) k, b (x + t • h) = a (x + t • h) →
      b x = a x ∧ b.linear h = a.linear h) :
    ∀ t ∈ Icc (0 : ℝ) k, f (x + t • h) = a (x + t • h) := by
  classical
  let line (t : ℝ) := x + t • h
  have hl : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  let E (b : Space d →ᵃ[ℝ] ℝ) := {t | f (line t) = b (line t)}
  let T := S.filter (fun b => b x ≠ a x ∨ b.linear h ≠ a.linear h)
  let U := ⋃ b ∈ T, E b
  have hE (b : Space d →ᵃ[ℝ] ℝ) : IsClosed (E b) :=
    isClosed_eq (hc.comp hl) (b.continuous_of_finiteDimensional.comp hl)
  have hU : IsClosed U := T.finite_toSet.isClosed_biUnion (fun b _ => hE b)
  have hcover : Icc (0 : ℝ) k ⊆ E a ∪ U := by
    intro t ht
    obtain ⟨b, hb, he⟩ := hS (line t)
    by_cases he' : b x = a x ∧ b.linear h = a.linear h
    · left
      change f (line t) = a (line t)
      rw [he]
      dsimp [line]
      rw [affine_line, affine_line, he'.1, he'.2]
    · right
      exact mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, by tauto⟩, he⟩
  have h0 : ((Icc (0 : ℝ) k) ∩ E a).Nonempty :=
    ⟨0, ⟨le_rfl, hk⟩, by simpa [E, line] using ha⟩
  intro t ht
  by_contra ht'
  have htu : t ∈ U := (hcover ht).resolve_left ht'
  obtain ⟨v, hv, hve, hvu⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    (E a) U (hE a) hU hcover h0 ⟨t, ht, htu⟩
  obtain ⟨b, hb, hbe⟩ := mem_iUnion₂.mp hvu
  have hc' := hcross b (Finset.mem_filter.mp hb).1 v hv (hbe.symm.trans hve)
  exact (Finset.mem_filter.mp hb).2.elim (fun hne => hne hc'.1) (fun hne => hne hc'.2)


set_option maxHeartbeats 600000 in
/-- The bounded part of an affine slab has volume at most a constant times its width. -/
private theorem slab_volume {n : ℕ} (a : Space (n + 1) →ᵃ[ℝ] ℝ)
    (R c : ℝ) (hc : 0 ≤ c) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ r ≥ (0 : ℝ),
      volume {x | ‖x‖ ≤ R ∧ a.linear ≠ 0 ∧ |a x| ≤ c * r} ≤ B * ENNReal.ofReal r := by
  classical
  by_cases ha : a.linear = 0
  · exact ⟨0, by simp, fun r hr => by simp [ha]⟩
  have he : ∃ i : Fin (n + 1), a.linear (Pi.single i 1) ≠ 0 := by
    by_contra! H
    apply ha
    apply LinearMap.ext
    intro x
    rw [← Finset.univ_sum_single x, map_sum]
    simp only [LinearMap.zero_apply, map_sum, Finset.sum_const_zero]
    apply Finset.sum_eq_zero
    intro i hi
    rw [show Pi.single i (x i) = x i • Pi.single i (1 : ℝ) by
      ext j
      by_cases e : j = i <;> simp [e]]
    simp [H]
  obtain ⟨i, hi⟩ := he
  let w := a.linear (Pi.single i 1)
  let B := Metric.closedBall (0 : Space n) R
  refine ⟨ENNReal.ofReal (2 * c / |w|) * volume B,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_closedBall_lt_top), ?_⟩
  intro r hr
  let e : Space (n + 1) ≃ᵐ ℝ × Space n :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hmp : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Space n))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  let S := {x : Space (n + 1) | ‖x‖ ≤ R ∧ a.linear ≠ 0 ∧ |a x| ≤ c * r}
  have hms : MeasurableSet S := by
    have hm₁ : Continuous (fun x : Space (n + 1) => ‖x‖) := continuous_norm
    have hm₂ : Continuous (fun x => |a x|) := a.continuous_of_finiteDimensional.abs
    have h₁ : MeasurableSet {x : Space (n + 1) | ‖x‖ ≤ R} :=
      measurableSet_le hm₁.measurable measurable_const
    have h₂ : MeasurableSet {x : Space (n + 1) | |a x| ≤ c * r} :=
      measurableSet_le hm₂.measurable measurable_const
    have heq : S = {x | ‖x‖ ≤ R} ∩ {x | |a x| ≤ c * r} := by
      ext x
      simp [S, ha]
    rw [heq]
    exact h₁.inter h₂
  change volume S ≤ _
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable hms,
    Measure.prod_apply_symm (hmp.measurable hms)]
  let W : ℝ≥0∞ := ENNReal.ofReal (2 * c / |w|) * ENNReal.ofReal r
  have hw : 0 < |w| := abs_pos.mpr hi
  have hsection (y : Space n) :
      volume ((fun u : ℝ => (u, y)) ⁻¹' (e.symm ⁻¹' S)) ≤
        B.indicator (fun _ => W) y := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      let v := -(a (i.insertNth (α := fun _ => ℝ) 0 y)) / w
      have hsub : ((fun u : ℝ => (u, y)) ⁻¹' (e.symm ⁻¹' S)) ⊆
          Icc (v - c * r / |w|) (v + c * r / |w|) := by
        intro u hu
        change e.symm (u, y) ∈ S at hu
        have hid : e.symm (u, y) = i.insertNth (α := fun _ => ℝ) 0 y + u • Pi.single i (1 : ℝ) := by
          change i.insertNth (α := fun _ => ℝ) u y = _
          ext j
          refine i.succAboveCases ?_ (fun l => ?_) j <;> simp
        have hv : w * v = -a (i.insertNth (α := fun _ => ℝ) 0 y) := by
          dsimp [v]
          field_simp [show w ≠ 0 from hi]
        have hsl := hu.2.2
        rw [hid, affine_line] at hsl
        change |a (i.insertNth (α := fun _ => ℝ) 0 y) + u * w| ≤ c * r at hsl
        rw [show a (i.insertNth (α := fun _ => ℝ) 0 y) + u * w = (u - v) * w by linarith [hv], abs_mul] at hsl
        have H := abs_le.mp ((le_div_iff₀ hw).mpr hsl)
        exact ⟨by linarith [H.1], by linarith [H.2]⟩
      refine (measure_mono hsub).trans_eq ?_
      unfold W
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * c / |w|)]
      congr 1
      ring
    · rw [indicator_of_notMem hy]
      have hzero : ((fun u : ℝ => (u, y)) ⁻¹' (e.symm ⁻¹' S)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        apply hy
        change y ∈ Metric.closedBall (0 : Space n) R
        rw [Metric.mem_closedBall, dist_zero_right]
        change e.symm (u, y) ∈ S at hu
        apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu.1)).mpr
        intro j
        have H := (norm_le_pi_norm (e.symm (u, y)) (i.succAbove j)).trans hu.1
        simpa [e] using H
      simp [hzero]
  refine (lintegral_mono hsection).trans_eq ?_
  rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
  unfold W
  ac_rfl


set_option maxHeartbeats 600000 in
/-- An iterated difference of a compactly supported piecewise affine function vanishes
away from the slabs around the equality hyperplanes. -/
private theorem difference_upper {n m : ℕ} {f : Space (n + 1) → ℝ}
    (hf : PiecewiseAffine f) {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0)
    (p : ℝ≥0∞) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ h : Space (n + 1), ‖h‖ ≤ r →
      eLpNorm ((fwdDiff h)^[m + 2] f) p volume ≤
        C * ENNReal.ofReal r ^ (1 + 1 / p.toReal) := by
  classical
  obtain ⟨L, hL, hlip⟩ := selection_lipschitz hf
  obtain ⟨hc, S, hS⟩ := hf
  let k : ℕ := m + 2
  let T := S.product S
  let difference (ab : (Space (n + 1) →ᵃ[ℝ] ℝ) × (Space (n + 1) →ᵃ[ℝ] ℝ)) :=
    ab.2 - ab.1
  let width ab : ℝ := (k : ℝ) * ‖(difference ab).linear.toContinuousLinearMap‖
  let slab ab (r : ℝ) : Set (Space (n + 1)) :=
    {x | ‖x‖ ≤ R + k ∧ (difference ab).linear ≠ 0 ∧ |difference ab x| ≤ width ab * r}
  have hslab ab : ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ r ≥ (0 : ℝ),
      volume (slab ab r) ≤ B * ENNReal.ofReal r :=
    slab_volume (difference ab) (R + k) (width ab) (by unfold width; positivity)
  choose B hB hBounds using hslab
  let D := ∑ ab ∈ T, B ab
  let A : ℝ := 2 ^ (m + 1) * L
  have hA : 0 ≤ A := by unfold A; positivity
  have hex : 0 ≤ 1 / p.toReal := by positivity
  refine ⟨ENNReal.ofReal A * D ^ (1 / p.toReal),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hex (ENNReal.sum_lt_top.mpr fun ab _ => hB ab).ne),
    ?_⟩
  intro r hr h hh
  let U := ⋃ ab ∈ T, slab ab r
  have hU : volume U ≤ D * ENNReal.ofReal r := by
    refine (measure_biUnion_finset_le T (fun ab => slab ab r)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ab _ => hBounds ab r hr.1.le
  have hzero x (hx : x ∉ U) : (fwdDiff h)^[k] f x = 0 := by
    by_cases hxR : ‖x‖ ≤ R + k
    · obtain ⟨a, ha, hfa⟩ := hS x
      have hcross (b : Space (n + 1) →ᵃ[ℝ] ℝ) (hb : b ∈ S) (t : ℝ)
          (ht : t ∈ Icc (0 : ℝ) (k : ℝ))
          (he : b (x + t • h) = a (x + t • h)) :
          b x = a x ∧ b.linear h = a.linear h := by
        let ab := (a, b)
        have hab : ab ∈ T := Finset.mem_product.mpr ⟨ha, hb⟩
        have hdiff : difference ab (x + t • h) = 0 := by
          simpa [difference, ab, AffineMap.coe_sub] using sub_eq_zero.mpr he
        rw [affine_line] at hdiff
        have hlinear : (difference ab).linear = 0 := by
          by_contra hne
          apply hx
          refine mem_iUnion₂.mpr ⟨ab, hab, hxR, hne, ?_⟩
          have hnorm : |(difference ab).linear h| ≤
              ‖(difference ab).linear.toContinuousLinearMap‖ * ‖h‖ :=
            (difference ab).linear.toContinuousLinearMap.le_opNorm h
          rw [show difference ab x = -(t * (difference ab).linear h) by linarith,
            abs_neg, abs_mul, abs_of_nonneg ht.1]
          calc
            t * |(difference ab).linear h| ≤ (k : ℝ) * |(difference ab).linear h| :=
              mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
            _ ≤ width ab * r := by
              unfold width
              rw [mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact hnorm.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
        have hval : (difference ab).linear h = 0 := by simp [hlinear]
        simp only [difference, ab, AffineMap.sub_linear, LinearMap.sub_apply] at hval
        have hval' : difference ab x = 0 := by
          have H : (difference ab).linear h = 0 := by simp [hlinear]
          simpa [H] using hdiff
        simp only [difference, ab, AffineMap.coe_sub, Pi.sub_apply] at hval'
        exact ⟨sub_eq_zero.mp hval', sub_eq_zero.mp hval⟩
      have heq := eq_affine_along_segment hc S hS x h hfa (by positivity) hcross
      rw [diff_congr_samples h x k (fun j hj => by
        have H := heq j ⟨by positivity, by exact_mod_cast hj⟩
        simpa [Nat.cast_smul_eq_nsmul] using H), affine_diff_zero, Pi.zero_apply]
    · rw [fwdDiff_iter_eq_sum_shift]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : j ≤ k := by simpa using hj
      have htri : ‖x‖ ≤ ‖x + j • h‖ + (j : ℝ) * ‖h‖ := by
        have hjh : ‖j • h‖ = (j : ℝ) * ‖h‖ := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (by positivity)]
        simpa only [add_sub_cancel_right, hjh] using norm_sub_le (x + j • h) (j • h)
      have hsmall : (j : ℝ) * ‖h‖ ≤ k := by
        calc
          (j : ℝ) * ‖h‖ ≤ (k : ℝ) * 1 :=
            mul_le_mul (by exact_mod_cast hj') (hh.trans hr.2) (norm_nonneg _) (by positivity)
          _ = k := mul_one _
      have hz := hR (x + j • h) (by linarith [lt_of_not_ge hxR])
      rw [hz, smul_zero]
  let g := (fwdDiff h)^[k] f
  have hnorm : eLpNorm g p volume ≤ eLpNorm (U.indicator fun _ => A * r) p volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg hA hr.1.le), Real.norm_eq_abs]
      apply (iter_difference_bound hlip h (m + 1) x).trans
      unfold A
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hL) (by positivity)
    · rw [indicator_of_notMem hx, show g x = 0 from hzero x hx]
  refine (hnorm.trans (eLpNorm_indicator_const_le _ p)).trans ?_
  rw [Real.enorm_eq_ofReal (mul_nonneg hA hr.1.le), ENNReal.ofReal_mul hA]
  calc
    ENNReal.ofReal A * ENNReal.ofReal r * volume U ^ (1 / p.toReal) ≤
        ENNReal.ofReal A * ENNReal.ofReal r * (D * ENNReal.ofReal r) ^ (1 / p.toReal) := by
      gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hex,
        ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hr.1).ne' ENNReal.ofReal_ne_top,
        ENNReal.rpow_one]
      ac_rfl


private theorem pw_affine {d : ℕ} (a : Space d →ᵃ[ℝ] ℝ) : PiecewiseAffine a :=
  ⟨a.continuous_of_finiteDimensional, {a}, fun x => ⟨a, by simp, rfl⟩⟩

private theorem pw_choose {d : ℕ} {f g k : Space d → ℝ}
    (hf : PiecewiseAffine f) (hg : PiecewiseAffine g) (hk : Continuous k)
    (h : ∀ x, k x = f x ∨ k x = g x) : PiecewiseAffine k := by
  classical
  obtain ⟨_, fs, hfs⟩ := hf
  obtain ⟨_, gs, hgs⟩ := hg
  refine ⟨hk, fs ∪ gs, fun x => ?_⟩
  rcases h x with h | h
  · obtain ⟨a, ha, he⟩ := hfs x
    exact ⟨a, Finset.mem_union_left _ ha, h.trans he⟩
  · obtain ⟨a, ha, he⟩ := hgs x
    exact ⟨a, Finset.mem_union_right _ ha, h.trans he⟩

private theorem pw_max {d : ℕ} {f g : Space d → ℝ}
    (hf : PiecewiseAffine f) (hg : PiecewiseAffine g) :
    PiecewiseAffine (fun x => max (f x) (g x)) :=
  pw_choose hf hg (hf.1.max hg.1) fun x =>
    (le_total (g x) (f x)).imp max_eq_left max_eq_right

private theorem pw_min {d : ℕ} {f g : Space d → ℝ}
    (hf : PiecewiseAffine f) (hg : PiecewiseAffine g) :
    PiecewiseAffine (fun x => min (f x) (g x)) :=
  pw_choose hf hg (hf.1.min hg.1) fun x =>
    (le_total (f x) (g x)).imp min_eq_left min_eq_right

private theorem pw_const {d : ℕ} (c : ℝ) : PiecewiseAffine (fun _ : Space d => c) :=
  pw_affine (AffineMap.const ℝ (Space d) c)

private theorem pw_const_sub {d : ℕ} {f : Space d → ℝ} (hf : PiecewiseAffine f) (c : ℝ) :
    PiecewiseAffine (fun x => c - f x) := by
  classical
  obtain ⟨hc, S, hS⟩ := hf
  refine ⟨continuous_const.sub hc, S.image (fun a => AffineMap.const ℝ (Space d) c - a), ?_⟩
  intro x
  obtain ⟨a, ha, hx⟩ := hS x
  refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
  simp [AffineMap.coe_sub, hx]

private theorem pw_norm (n : ℕ) : PiecewiseAffine (fun x : Space (n + 1) => ‖x‖) := by
  classical
  let a (i : Fin (n + 1)) : Space (n + 1) →ᵃ[ℝ] ℝ := (LinearMap.proj i).toAffineMap
  refine ⟨continuous_norm, Finset.univ.image a ∪ Finset.univ.image (fun i => -a i), ?_⟩
  intro x
  have H := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (n + 1))) Finset.univ_nonempty
    (fun i => ‖x i‖₊)
  obtain ⟨i, _, hi⟩ := H
  rw [← Pi.nnnorm_def] at hi
  have hnorm : ‖x‖ = |x i| := by
    simpa only [coe_nnnorm, Real.norm_eq_abs] using congrArg (fun a : ℝ≥0 => (a : ℝ)) hi
  by_cases hx : 0 ≤ x i
  · exact ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      hnorm.trans (abs_of_nonneg hx)⟩
  · exact ⟨-a i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      hnorm.trans (abs_of_neg (lt_of_not_ge hx))⟩

private theorem compact_extension {n : ℕ} {f : Space (n + 1) → ℝ}
    (hf : PiecewiseAffine f) {Ω : Set (Space (n + 1))} (hb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) :
    ∃ g : Space (n + 1) → ℝ, PiecewiseAffine g ∧ Set.EqOn g f Ω ∧ MemLp g p volume ∧
      ∃ R : ℝ, ∀ x, R < ‖x‖ → g x = 0 := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space (n + 1))).mp hb
  obtain ⟨L, hL, hlip⟩ := selection_lipschitz hf
  let R := max R₀ 0
  let M := L * R + |f 0|
  let T := M + R
  let τ (x : Space (n + 1)) := max 0 (T - ‖x‖)
  let g (x : Space (n + 1)) := max (0 - τ x) (min (f x) (τ x))
  have ht : PiecewiseAffine τ := pw_max (pw_const 0) (pw_const_sub (pw_norm n) T)
  have hg : PiecewiseAffine g := pw_max (pw_const_sub ht 0) (pw_min hf ht)
  have hM : 0 ≤ M := by dsimp [M, R]; positivity
  have hT : 0 ≤ T := by dsimp [T, R]; positivity
  have hsupport x (hx : T < ‖x‖) : g x = 0 := by
    have H : τ x = 0 := max_eq_left (by linarith : T - ‖x‖ ≤ 0)
    simp [g, H]
  refine ⟨g, hg, ?_, ?_, T, hsupport⟩
  · intro x hx
    have hxR : ‖x‖ ≤ R := (by simpa using hR₀ hx : ‖x‖ ≤ R₀).trans (le_max_left _ _)
    have hnorm : |f x| ≤ M := by
      calc
        |f x| ≤ |f x - f 0| + |f 0| := by
          simpa using abs_add_le (f x - f 0) (f 0)
        _ ≤ M := by
          have H : |f x - f 0| ≤ L * ‖x‖ := by simpa using hlip 0 x
          unfold M
          exact add_le_add (H.trans (mul_le_mul_of_nonneg_left hxR hL)) le_rfl
    have hτ : M ≤ τ x := (by dsimp [T]; linarith : M ≤ T - ‖x‖).trans (le_max_right _ _)
    have H := abs_le.mp (hnorm.trans hτ)
    simp [g, min_eq_left H.2, max_eq_right (by simpa using H.1)]
  · refine ⟨hg.1.aestronglyMeasurable, ?_⟩
    let U := Metric.closedBall (0 : Space (n + 1)) T
    have hbnd : eLpNorm g p volume ≤ eLpNorm (U.indicator fun _ => T) p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, Real.norm_eq_abs, Real.norm_of_nonneg hT]
        have ht₀ : 0 ≤ τ x := le_max_left _ _
        have ht₁ : τ x ≤ T := max_le hT (by linarith [norm_nonneg x])
        apply abs_le.mpr
        refine ⟨?_, ?_⟩
        · change -T ≤ max (0 - τ x) (min (f x) (τ x))
          exact (by linarith : -T ≤ 0 - τ x).trans (le_max_left _ _)
        · exact (max_le (by linarith) (min_le_right _ _)).trans ht₁
      · rw [indicator_of_notMem hx, hsupport x (by simpa [U] using hx)]
    exact hbnd.trans_lt (memLp_indicator_const p Metric.isClosed_closedBall.measurableSet T
      (Or.inr measure_closedBall_lt_top.ne)).eLpNorm_lt_top


private theorem kink_pw {n : ℕ} (a : ℝ) :
    PiecewiseAffine (fun x : Space (n + 1) => max 0 (a - x 0)) :=
  pw_max (pw_const 0) (pw_const_sub (pw_affine (LinearMap.proj (0 : Fin (n + 1))).toAffineMap) a)

set_option maxHeartbeats 600000 in
/-- On a box crossing the kink in one coordinate, only the initial sample contributes
to the difference. -/
private theorem difference_lower {n m : ℕ} {Ω : Set (Space (n + 1))}
    (ho : IsOpen Ω) (y : Space (n + 1)) (hy : y ∈ Ω) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (g : Space (n + 1) → ℝ),
        g =ᵐ[volume.restrict Ω] (fun x => max 0 (y 0 - x 0)) →
        ∀ t ∈ Ioc 0 δ, ∃ h : Space (n + 1), ‖h‖ ≤ t ∧
          C * ENNReal.ofReal t ^ (1 + 1 / p.toReal) ≤
            eLpNorm ((fwdDiff h)^[m + 2] g) p volume := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho y hy
  let ε : ℝ := r / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let k := m + 2
  let δ : ℝ := ε / k
  have hk : (0 : ℝ) < (k : ℝ) := by unfold k; positivity
  have hδ : 0 < δ := div_pos hε hk
  let V : ℝ≥0∞ := ENNReal.ofReal (1 / 4) * ENNReal.ofReal (2 * ε) ^ n
  have hV : 0 < V := by
    unfold V
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr
      (by positivity)) _).ne'
  have hVt : V < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  let C : ℝ≥0∞ := ENNReal.ofReal (1 / 4) * V ^ (1 / p.toReal)
  refine ⟨C, ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (ENNReal.rpow_pos hV hVt.ne).ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hVt.ne), δ, hδ, ?_⟩
  intro g he t ht
  have ht₀ : 0 ≤ t := ht.1.le
  let h : Space (n + 1) := Pi.single 0 t
  have hhn : ‖h‖ = t := by
    change ‖(Pi.single (0 : Fin (n + 1)) t : Space (n + 1))‖ = t
    rw [Pi.norm_single, Real.norm_of_nonneg ht.1.le]
  refine ⟨h, hhn.le, ?_⟩
  let f (x : Space (n + 1)) := max 0 (y 0 - x 0)
  let lo : Space (n + 1) := Fin.cases (y 0 - t / 2) (fun i => y i.succ - ε)
  let hi : Space (n + 1) := Fin.cases (y 0 - t / 4) (fun i => y i.succ + ε)
  let U := Icc lo hi
  have hx0 (x : Space (n + 1)) (hx : x ∈ U) :
      y 0 - t / 2 ≤ x 0 ∧ x 0 ≤ y 0 - t / 4 := ⟨hx.1 0, hx.2 0⟩
  have hvol : volume U = V * ENNReal.ofReal t := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_succ]
    simp only [lo, hi, Fin.cases_zero, Fin.cases_succ, V]
    have h₀ : y 0 - t / 4 - (y 0 - t / 2) = (1 / 4) * t := by ring
    simp_rw [h₀, show ∀ i : Fin n, y i.succ + ε - (y i.succ - ε) = 2 * ε by
      intro i; ring]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_mul (by norm_num)]
    ac_rfl
  have hvolpos : volume U ≠ 0 := by
    rw [hvol]
    exact (ENNReal.mul_pos hV.ne' (ENNReal.ofReal_pos.mpr ht.1).ne').ne'
  have hshift0 (x : Space (n + 1)) (j : ℕ) :
      (x + j • h) 0 = x 0 + (j : ℝ) * t := by
    simp [h, nsmul_eq_mul]
  have hst : (k : ℝ) * t ≤ ε := by
    simpa [δ, mul_comm] using (le_div_iff₀ hk).mp ht.2
  have hsmall : t ≤ ε := by
    have hle : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from by unfold k; omega)
    exact (by simpa using mul_le_mul_of_nonneg_right hle ht.1.le : t ≤ (k : ℝ) * t).trans hst
  have hshift (x : Space (n + 1)) (hx : x ∈ U) (j : ℕ) (hj : j ≤ k) :
      x + j • h ∈ Ω := by
    apply hball
    change ‖x + j • h - y‖ < r
    have H : ‖x + j • h - y‖ ≤ ε := by
      apply (pi_norm_le_iff_of_nonneg hε.le).2
      intro i
      refine Fin.cases ?_ (fun b => ?_) i
      · change |(x + j • h) 0 - y 0| ≤ ε
        rw [hshift0]
        have h₁ : 0 ≤ (j : ℝ) * t := by positivity
        have h₂ : (j : ℝ) * t ≤ ε :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) ht.1.le).trans hst
        have H := hx0 x hx
        exact abs_le.mpr ⟨by linarith [H.1], by linarith [H.2]⟩
      · have h₁ : y b.succ - ε ≤ x b.succ := hx.1 b.succ
        have h₂ : x b.succ ≤ y b.succ + ε := hx.2 b.succ
        change |(x + j • h) b.succ - y b.succ| ≤ ε
        simp [h]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact H.trans_lt (by dsimp [ε]; linarith)
  have hdiff (x : Space (n + 1)) (hx : x ∈ U) :
      t / 4 ≤ |(fwdDiff h)^[k] f x| := by
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_eq_single 0]
    · have H := hx0 x hx
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_nsmul,
        add_zero, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
      have Hf : f x = y 0 - x 0 := max_eq_right (by linarith [ht.1])
      rw [Hf, abs_of_nonneg (by linarith [ht.1])]
      linarith [H.2]
    · intro j _ hj
      have H := hx0 x hx
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      have hmul : t ≤ (j : ℝ) * t := by simpa using mul_le_mul_of_nonneg_right hj' ht.1.le
      have Hf : f (x + j • h) = 0 := by
        unfold f
        rw [hshift0]
        exact max_eq_left (by linarith [H.1, ht.1])
      rw [Hf, smul_zero]
    · simp
  have he₀ : ∀ᵐ x ∂(volume : Measure (Space (n + 1))), x ∈ Ω → g x = f x :=
    (ae_restrict_iff' ho.measurableSet).mp he
  have hes : ∀ᵐ x ∂(volume : Measure (Space (n + 1))), ∀ j : ℕ,
      x + j • h ∈ Ω → g (x + j • h) = f (x + j • h) := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_add_right volume (j • h)).quasiMeasurePreserving.ae he₀
  have hnorm : eLpNorm (U.indicator fun _ => t / 4) p volume ≤
      eLpNorm ((fwdDiff h)^[k] g) p volume := by
    apply eLpNorm_mono_ae
    filter_upwards [hes] with x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, Real.norm_of_nonneg (by positivity : 0 ≤ t / 4),
        diff_congr_samples h x k (fun j hj => hx j (hshift x hxU j hj)), Real.norm_eq_abs]
      exact hdiff x hxU
    · rw [indicator_of_notMem hxU, norm_zero]
      exact norm_nonneg _
  refine le_trans ?_ hnorm
  rw [eLpNorm_indicator_const' isClosed_Icc.measurableSet hvolpos hp, hvol,
    Real.enorm_eq_ofReal (by positivity : 0 ≤ t / 4),
    show t / 4 = (1 / 4) * t by ring, ENNReal.ofReal_mul (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht.1).ne' ENNReal.ofReal_ne_top,
    ENNReal.rpow_one]
  unfold C
  exact le_of_eq (by ac_rfl)

end OMA.S_mo_476983

set_option maxHeartbeats 1000000 in
open OMA.S_mo_476983 in
theorem OMA.solution : type_of% @OMA.S_mo_476983.main := by
  intro d hd
  cases d with
  | zero => omega
  | succ n =>
    intro Ω ho hne hb _ p q s hp hq _
    constructor
    · intro h
      obtain ⟨y, hy⟩ := hne
      obtain ⟨g, hg, he⟩ := h _ (kink_pw (y 0))
      obtain ⟨C, hC, hCt, δ, hδ, hlower⟩ :=
        difference_lower (m := ⌊s⌋₊) ho y hy
          (ne_of_gt (zero_lt_one.trans_le hp))
      have hto : Tendsto dyadic atTop (𝓝 (0 : ℝ)) := by
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (hto.eventually (gt_mem_nhds hδ))
      refine necessary_scales hq hC hCt _ J (fun j hj => ?_) hg.2
      obtain ⟨h, hh, HL⟩ := hlower g he (dyadic j) ⟨dyadic_pos j, (hJ j hj).le⟩
      unfold scaleValue
      calc
        C * ENNReal.ofReal (dyadic j) ^ (1 + 1 / p.toReal - s) =
          ENNReal.ofReal (dyadic j) ^ (-s) *
            (C * ENNReal.ofReal (dyadic j) ^ (1 + 1 / p.toReal)) := by
              rw [sub_eq_add_neg, ENNReal.rpow_add _ _
                (ENNReal.ofReal_pos.mpr (dyadic_pos j)).ne' ENNReal.ofReal_ne_top]
              ac_rfl
        _ ≤ _ := by
          apply enn_mul_le _ _
          let h' : {v : Space (n + 1) // ‖v‖ ≤ dyadic j} := ⟨h, hh⟩
          exact HL.trans (le_iSup
            (fun v : {v : Space (n + 1) // ‖v‖ ≤ dyadic j} =>
              eLpNorm ((fwdDiff v.1)^[⌊s⌋₊ + 2] g) p volume) h')
    · intro hs f hf
      obtain ⟨g, hg, heq, hLp, R, hR⟩ := compact_extension hf hb p
      obtain ⟨C, hC, hupper⟩ := difference_upper (m := ⌊s⌋₊) hg hR p
      refine ⟨g, ⟨hLp, finite_scales hq hs hC _ (fun j => ?_)⟩,
        (ae_restrict_iff' ho.measurableSet).mpr (.of_forall fun x hx => heq hx)⟩
      unfold scaleValue
      calc
        _ ≤ ENNReal.ofReal (dyadic j) ^ (-s) *
            (C * ENNReal.ofReal (dyadic j) ^ (1 + 1 / p.toReal)) :=
          enn_mul_le (iSup_le fun h : {v : Space (n + 1) // ‖v‖ ≤ dyadic j} =>
            hupper (dyadic j) ⟨dyadic_pos j, dyadic_le_one j⟩ h.1 h.2) _
        _ = C * ENNReal.ofReal (dyadic j) ^ (1 + 1 / p.toReal - s) := by
          symm
          rw [sub_eq_add_neg, ENNReal.rpow_add (1 + 1 / p.toReal) (-s)
            (ENNReal.ofReal_pos.mpr (dyadic_pos j)).ne' ENNReal.ofReal_ne_top]
          ac_rfl
