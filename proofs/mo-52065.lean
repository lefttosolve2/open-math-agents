import OMAStatements.S_mo_52065

namespace OMA.S_mo_52065
open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal FourierTransform ComplexInnerProductSpace

lemma mul_rep (a : LInfinity) (f : LTwo) : (multiplyBy a f : ℝ → ℂ) =ᵐ[volume] fun x => a x * f x := by
  unfold multiplyBy
  rw [ContinuousLinearMap.holderL_apply_apply]
  exact ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.mul ℂ ℂ) a f

noncomputable abbrev opF : Operators := (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
noncomputable abbrev opI : Operators := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap
noncomputable abbrev lpSch (p : ℝ≥0∞) (f : SchwartzMap ℝ ℂ) := f.toLp p (volume : Measure ℝ)

lemma opIF : opI * opF = 1 := by
  ext1 f
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply f

lemma norm_opI : ‖opI‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound opI zero_le_one (fun f => ?_)
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm f‖ ≤ 1 * ‖f‖
  rw [one_mul, LinearIsometryEquiv.norm_map]

noncomputable def timesSch (b f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (b : ℝ → ℂ) f

lemma timesSch_apply (b f : SchwartzMap ℝ ℂ) (x : ℝ) : timesSch b f x = b x * f x := by
  rw [timesSch, SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth]
  rfl

lemma mul_sch (b f : SchwartzMap ℝ ℂ) :
    multiplyBy (lpSch ⊤ b) (lpSch 2 f) = lpSch 2 (timesSch b f) := by
  apply Lp.ext
  filter_upwards [mul_rep (lpSch ⊤ b) (lpSch 2 f), b.coeFn_toLp ⊤ volume, f.coeFn_toLp 2 volume,
    (timesSch b f).coeFn_toLp 2 volume] with x h hb hf hg
  rw [h, hb, hf, hg, timesSch_apply]

set_option maxHeartbeats 1000000 in
lemma timesSch_l1 (b f : SchwartzMap ℝ ℂ) : ‖lpSch 1 (timesSch b f)‖ ≤ ‖lpSch 2 b‖ * ‖lpSch 2 f‖ := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hB : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound B (show (0 : ℝ) ≤ 1 by norm_num) (fun z => ?_)
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound (B z) (norm_nonneg z) (fun w => ?_)
    change ‖z * w‖ ≤ ‖z‖ * ‖w‖
    exact (norm_mul _ _).le
  have he : lpSch 1 (timesSch b f) = B.holder 1 (lpSch 2 b) (lpSch 2 f) := by
    apply Lp.ext
    filter_upwards [(timesSch b f).coeFn_toLp 1 volume, B.coeFn_holder (r := 1) (lpSch 2 b) (lpSch 2 f), b.coeFn_toLp 2 volume, f.coeFn_toLp 2 volume] with x h hg hb hf
    rw [h, hg, hb, hf, timesSch_apply]
    rfl
  rw [he]
  refine (B.norm_holder_apply_apply_le (r := 1) (lpSch 2 b) (lpSch 2 f)).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg (lpSch 2 b))) (norm_nonneg (lpSch 2 f))

lemma sch_fourier_bound (f : SchwartzMap ℝ ℂ) (x : ℝ) : ‖(𝓕 f) x‖ ≤ ‖lpSch 1 f‖ := by
  rw [L1.norm_eq_integral_norm]
  have he : (∫ y, ‖lpSch 1 f y‖) = ∫ y, ‖f y‖ := by
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp 1 volume] with y hy
    rw [hy]
  rw [he]
  change ‖((𝓕 f : SchwartzMap ℝ ℂ) : ℝ → ℂ) x‖ ≤ _
  rw [SchwartzMap.fourier_coe]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) (f : ℝ → ℂ) x

set_option maxHeartbeats 1500000 in
lemma sandwich (b : SchwartzMap ℝ ℂ) :
    ‖multiplyBy (lpSch ⊤ b) * opF * multiplyBy (lpSch ⊤ b)‖ ≤ ‖lpSch 2 b‖ ^ 2 := by
  let P := multiplyBy (lpSch ⊤ b)
  let K : Operators := P * opF * P
  change ‖K‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound K (sq_nonneg ‖lpSch 2 b‖) (fun g => ?_)
  apply DenseRange.induction_on (p := fun g : LTwo => ‖K g‖ ≤ ‖lpSch 2 b‖ ^ 2 * ‖g‖)
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top) g
  · exact isClosed_le (K.continuous.norm) (continuous_const.mul continuous_norm)
  intro f
  change ‖P (𝓕 (P (lpSch 2 f)))‖ ≤ _
  rw [show P (lpSch 2 f) = lpSch 2 (timesSch b f) from mul_sch b f, SchwartzMap.toLp_fourier_eq]
  change ‖P (lpSch 2 (𝓕 (timesSch b f)))‖ ≤ ‖lpSch 2 b‖ ^ 2 * ‖lpSch 2 f‖
  let c := ‖lpSch 2 b‖ * ‖lpSch 2 f‖
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ‖c • lpSch 2 b‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [mul_rep (lpSch ⊤ b) (lpSch 2 (𝓕 (timesSch b f))), b.coeFn_toLp ⊤ volume,
        b.coeFn_toLp 2 volume, (𝓕 (timesSch b f)).coeFn_toLp 2 volume, Lp.coeFn_smul c (lpSch 2 b)] with x h hb hb' hf hs
      change ‖(P (lpSch 2 (𝓕 (timesSch b f)))) x‖ ≤ ‖(c • lpSch 2 b) x‖
      rw [h, hb, hf, hs]
      change ‖b x * (𝓕 (timesSch b f)) x‖ ≤ ‖c • (lpSch 2 b) x‖
      rw [hb', norm_smul, Real.norm_of_nonneg hc, norm_mul, mul_comm c]
      exact mul_le_mul_of_nonneg_left ((sch_fourier_bound _ _).trans (timesSch_l1 b f)) (norm_nonneg _)
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg hc]; dsimp only [c]; ring

noncomputable def cb : ContDiffBump (0 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
noncomputable def cut (x : ℝ) : ℂ := (cb x : ℝ)
lemma cut_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) cut := Complex.ofRealCLM.contDiff.comp cb.contDiff
lemma cut_support : HasCompactSupport cut := cb.hasCompactSupport.comp_left Complex.ofReal_zero
lemma cut_norm (x : ℝ) : ‖cut x‖ ≤ 1 := by
  simpa [cut, abs_of_nonneg (cb.nonneg (x := x))] using cb.le_one (x := x)
lemma cut_one {x : ℝ} (hx : |x| ≤ 1/8) : cut x = 1 := by
  have h : x ∈ Metric.closedBall (0 : ℝ) cb.rIn := by simpa [cb, Real.dist_eq] using hx
  simp [cut, cb.one_of_mem_closedBall h]
lemma cut_zero {x : ℝ} (hx : 1/4 ≤ |x|) : cut x = 0 := by
  have h : cb.rOut ≤ dist x 0 := by simpa [cb, Real.dist_eq] using hx
  simp [cut, cb.zero_of_le_dist h]
lemma cut_top : MemLp cut ⊤ (volume : Measure ℝ) :=
  memLp_top_of_bound cut_smooth.continuous.aestronglyMeasurable 1 (Eventually.of_forall cut_norm)
lemma cut_pc : IsPC cut := by
  refine ⟨cut_top, ⟨0, ?_⟩, ⟨0, ?_⟩, fun x => ⟨⟨cut x, ?_⟩, ⟨cut x, ?_⟩⟩⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-(1/4 : ℝ))] with x hx
    exact (cut_zero (by rw [abs_of_nonpos (by linarith)]; linarith)).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1/4 : ℝ)] with x hx
    exact (cut_zero (by rw [abs_of_nonneg (by linarith)]; exact hx)).symm
  · exact cut_smooth.continuous.continuousAt.continuousWithinAt
  · exact cut_smooth.continuous.continuousAt.continuousWithinAt
lemma of_pc {f : ℝ → ℂ} (h : IsPC f) : h.1.toLp f ∈ coefficientAlgebra := by
  apply subset_closure
  exact ⟨f, Algebra.subset_adjoin (Or.inl h), h.1.coeFn_toLp.symm⟩
noncomputable def cutS : SchwartzMap ℝ ℂ := cut_support.toSchwartzMap cut_smooth
lemma cutS_norm : ‖lpSch 2 cutS‖ ≤ Real.sqrt (1/2) := by
  classical
  let J := Icc (-(1/4 : ℝ)) (1/4)
  have hm : volume J = ENNReal.ofReal (1/2) := by rw [Real.volume_Icc]; congr 1; ring
  let u : LTwo := indicatorConstLp 2 (measurableSet_Icc : MeasurableSet J) (by rw [hm]; simp) 1
  calc
    ‖lpSch 2 cutS‖ ≤ ‖u‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [cutS.coeFn_toLp 2 volume, (indicatorConstLp_coeFn : (u : ℝ → ℂ) =ᵐ[volume] J.indicator (fun _ => 1))] with x hx hy
      rw [hx, hy]
      change ‖cut x‖ ≤ ‖J.indicator (fun _ => (1 : ℂ)) x‖
      by_cases h : x ∈ J
      · rw [indicator_of_mem h, norm_one]; exact cut_norm x
      · have hh : 1/4 ≤ |x| := by
          by_contra! hlt
          exact h ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
        simp [cut_zero hh]
    _ = Real.sqrt (1/2) := by
      rw [norm_indicatorConstLp]
      · change ‖(1 : ℂ)‖ * (volume J).toReal ^ (1 / (2 : ℝ≥0∞).toReal) = _
        rw [hm, ENNReal.toReal_ofReal (by norm_num), Real.sqrt_eq_rpow]
        norm_num
      · norm_num
      · norm_num

lemma aux_ne (x : ℝ) : NeBot (nhdsWithin x (Ioi x) ⊓ ae (volume : Measure ℝ)) := by
  rw [Filter.inf_neBot_iff]
  intro s hs t ht
  obtain ⟨y, hy, hys⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  by_contra hc
  have hz : volume (Ioo x y) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ht)
    intro z hz hzt
    exact hc ⟨z, hys hz, hzt⟩
  change x < y at hy
  simp [Real.volume_Ioo, not_le.mpr hy] at hz
lemma aux_ne' (x : ℝ) : NeBot (nhdsWithin x (Iio x) ⊓ ae (volume : Measure ℝ)) := by
  rw [Filter.inf_neBot_iff]
  intro s hs t ht
  obtain ⟨y, hy, hys⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  by_contra hc
  have hz : volume (Ioo y x) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ht)
    intro z hz hzt
    exact hc ⟨z, hys hz, hzt⟩
  change y < x at hy
  simp [Real.volume_Ioo, not_le.mpr hy] at hz
lemma const_mem (c : ℂ) : MemLp (fun _ : ℝ => c) ⊤ (volume : Measure ℝ) :=
  memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (Eventually.of_forall fun _ => le_rfl)
noncomputable def constC (c : ℂ) : LInfinity := (const_mem c).toLp _
lemma trunc_eq {v : ℝ} (hv : 0 < v) {f : ℝ → ℂ} (hf : MemLp f ⊤ (volume : Measure ℝ))
    (hc : Continuous f) {c : ℂ} (h : ∀ x ∈ Icc (-v) v, f x = c) :
    truncate v (hf.toLp f) = constC c := by
  have hlim (x : ℝ) (s : Set ℝ) [NeBot (nhdsWithin x s ⊓ ae (volume : Measure ℝ))] :
      Filter.lim (Filter.map (hf.toLp f : ℝ → ℂ) (nhdsWithin x s ⊓ ae volume)) = f x := by
    apply lim_eq
    exact ((hc.tendsto x).mono_left (inf_le_left.trans nhdsWithin_le_nhds)).congr'
      (hf.coeFn_toLp.symm.filter_mono inf_le_right)
  have hl := @hlim (-v) (Ioi (-v)) (aux_ne (-v))
  have hr := @hlim v (Iio v) (aux_ne' v)
  rw [h _ ⟨le_rfl, by linarith⟩] at hl
  rw [h _ ⟨by linarith, le_rfl⟩] at hr
  unfold truncate
  dsimp only
  apply Lp.ext
  unfold constC
  refine (MemLp.coeFn_toLp _).trans ?_
  refine EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hl, hr]
  change (Iic (-v)).indicator (fun _ => c) x + ((Ioo (-v) v).indicator (⇑(hf.toLp f)) x + (Ici v).indicator (fun _ => c) x) = c
  by_cases hxa : x ≤ -v
  · have hxb : ¬ v ≤ x := by linarith
    simp [hxa, hxb, not_lt.mpr hxa]
  · by_cases hxb : v ≤ x
    · simp [hxa, hxb, not_lt.mpr hxb]
    · have hi : x ∈ Ioo (-v) v := ⟨lt_of_not_ge hxa, lt_of_not_ge hxb⟩
      simp [hxa, hxb, hi, hx, h x ⟨hi.1.le, hi.2.le⟩]

lemma const_alg (c : ℂ) : constC c ∈ coefficientAlgebra := by
  have h : IsPC (fun _ : ℝ => c) := ⟨const_mem c, ⟨c, tendsto_const_nhds⟩, ⟨c, tendsto_const_nhds⟩,
    fun _ => ⟨⟨c, tendsto_const_nhds⟩, ⟨c, tendsto_const_nhds⟩⟩⟩
  exact of_pc h
lemma const_mul (c : ℂ) : multiplyBy (constC c) = c • (1 : Operators) := by
  ext1 f
  apply Lp.ext
  filter_upwards [mul_rep (constC c) f, (const_mem c).coeFn_toLp, Lp.coeFn_smul c f] with x hx hy hz
  change ((multiplyBy (constC c)) f) x = (c • f) x
  change (constC c) x = c at hy
  rw [hx, hz, hy]
  rfl
noncomputable def datA (b : LInfinity) (i j : Fin 2) : LInfinity :=
  if i = 0 then constC 1 else if j = 0 then constC (-1) else b
noncomputable def datB (b : LInfinity) (i j : Fin 2) : LInfinity :=
  if i = 0 ∨ j = 1 then constC 1 else b
lemma sum_eval (b : LInfinity) : operatorSum (datA b) (datB b) =
    1 - opI * (multiplyBy b * opF * multiplyBy b) := by
  rw [operatorSum, Fin.sum_univ_two]
  simp [List.ofFn_succ, datA, datB]
  simp only [generator]
  let P := multiplyBy b
  let E := multiplyBy (constC 1)
  let D := multiplyBy (constC (-1))
  change (E * opI * E * opF) * (E * opI * E * opF) +
    (D * opI * P * opF) * (P * opI * E * opF) = 1 - opI * (P * opF * P)
  dsimp only [E, D]
  simp [const_mul, sub_eq_add_neg, mul_assoc, opIF]

lemma zero_notFredholm : ¬ (0 : Operators).IsFredholm := by
  intro h
  classical
  let J (n : ℕ) := Ioo (n : ℝ) (n + 1)
  let u (n : ℕ) : LTwo := indicatorConstLp 2 (measurableSet_Ioo : MeasurableSet (J n)) (by simp) 1
  have hn (n : ℕ) : u n ≠ 0 := by
    have hh : ‖u n‖ = 1 := by simp [u, norm_indicatorConstLp]
    intro he
    simp [he] at hh
  have hu (n : ℕ) : (u n : ℝ → ℂ) =ᵐ[volume] (J n).indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hl : LinearIndependent ℂ u := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero hn
    intro n m hnm
    rw [L2.inner_def]
    have hh : (fun x => inner ℂ (u n x) (u m x)) =ᵐ[volume] (fun _ => 0) := by
      filter_upwards [hu n, hu m] with x hx hy
      rw [hx, hy]
      by_cases hxn : x ∈ J n
      · have hxm : x ∉ J m := by
          intro hxm
          change (n : ℝ) < x ∧ x < (n : ℝ) + 1 at hxn
          change (m : ℝ) < x ∧ x < (m : ℝ) + 1 at hxm
          rcases lt_or_gt_of_ne hnm with hlt | hlt
          · have hh : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
            linarith [hxn.2, hxm.1]
          · have hh : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
            linarith [hxm.2, hxn.1]
        simp [indicator_of_notMem hxm]
      · simp [indicator_of_notMem hxn]
    rw [integral_congr_ae hh, integral_zero]
  have := h.finite_ker
  let F : LTwo →ₗ[ℂ] LinearMap.ker (0 : Operators).toLinearMap :=
    (LinearMap.id : LTwo →ₗ[ℂ] LTwo).codRestrict _ (fun x => by simp)
  have hF : Function.Injective F := fun _ _ he => congrArg Subtype.val he
  have : FiniteDimensional ℂ LTwo := FiniteDimensional.of_injective F hF
  have : Finite ℕ := hl.finite
  exact not_finite ℕ

end OMA.S_mo_52065

open OMA.S_mo_52065
open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_52065.main) := by
  intro h
  let v : ℝ := 1/8
  have hv : 0 < v := by norm_num [v]
  let b : LInfinity := lpSch ⊤ cutS
  have he : b = cut_top.toLp cut := rfl
  have ha : b ∈ coefficientAlgebra := by rw [he]; exact of_pc cut_pc
  have hb : truncate v b = constC 1 := by
    rw [he]
    apply trunc_eq hv cut_top cut_smooth.continuous
    intro x hx
    exact cut_one (abs_le.mpr hx)
  have hc (c : ℂ) : truncate v (constC c) = constC c :=
    trunc_eq hv (const_mem c) continuous_const (fun _ _ => rfl)
  have hA (i j : Fin 2) : datA b i j ∈ coefficientAlgebra := by
    unfold datA
    split_ifs <;> first | exact const_alg _ | exact ha
  have hB (i j : Fin 2) : datB b i j ∈ coefficientAlgebra := by
    unfold datB
    split_ifs <;> first | exact const_alg _ | exact ha
  have hunit : IsUnit (operatorSum (datA b) (datB b)) := by
    rw [sum_eval]
    apply isUnit_one_sub_of_norm_lt_one
    refine (norm_mul_le _ _).trans_lt ?_
    have hsq : ‖lpSch 2 cutS‖ ^ 2 ≤ (Real.sqrt (1/2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) cutS_norm 2
    calc
      _ ≤ 1 * ‖lpSch 2 cutS‖ ^ 2 := mul_le_mul norm_opI (sandwich cutS) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (Real.sqrt (1/2)) ^ 2 := mul_le_mul_of_nonneg_left hsq zero_le_one
      _ < 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hf := h v hv 2 2 (by norm_num) (by norm_num) (datA b) (datB b) hA hB hunit
  have ea : (fun i j => truncate v (datA b i j)) = datA (constC 1) := by
    funext i j
    simp only [datA, apply_ite (truncate v), hb, hc]
  have eb : (fun i j => truncate v (datB b i j)) = datB (constC 1) := by
    funext i j
    simp only [datB, apply_ite (truncate v), hb, hc]
  rw [ea, eb, sum_eval] at hf
  apply zero_notFredholm
  simpa only [const_mul, one_smul, one_mul, mul_one, opIF, sub_self] using hf