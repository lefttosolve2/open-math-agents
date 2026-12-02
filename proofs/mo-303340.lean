import OMAStatements.S_mo_303340
import Mathlib

namespace W285B

open MeasureTheory

noncomputable abbrev HH := Lp ℝ 2 (Measure.count : Measure ℕ)

noncomputable def e (n : ℕ) : HH :=
  indicatorConstLp 2 (measurableSet_singleton n) (by simp) (1 : ℝ)

theorem inner_e (n : ℕ) (f : HH) : inner ℝ (e n) f = f n := by
  unfold e
  rw [L2.inner_indicatorConstLp_one]
  rw [integral_singleton]
  simp

theorem e_apply (n m : ℕ) : (e n : ℕ → ℝ) m = if m = n then 1 else 0 := by
  have h := indicatorConstLp_coeFn (p := 2) (hs := measurableSet_singleton n)
    (hμs := (by simp : (Measure.count : Measure ℕ) {n} ≠ ⊤)) (c := (1 : ℝ))
  rw [Filter.EventuallyEq, ae_iff, Measure.count_eq_zero_iff] at h
  have hm : (e n : ℕ → ℝ) m = Set.indicator {n} (fun _ => (1 : ℝ)) m := by
    by_contra hne
    have : m ∈ {a | ¬ (indicatorConstLp 2 (measurableSet_singleton n)
      (by simp : (Measure.count : Measure ℕ) {n} ≠ ⊤) (1 : ℝ) : ℕ → ℝ) a =
        Set.indicator {n} (fun _ => (1 : ℝ)) a} := hne
    rw [h] at this
    exact this
  rw [hm]
  simp [Set.indicator_apply]

theorem orth : Orthonormal ℝ e := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_e, e_apply]

end W285B

namespace W285B

open MeasureTheory

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def idx (y : E1) : ℕ := ⌊‖y‖⌋₊ + 1

noncomputable def gfun (f : HH) : E1 → ℝ := fun y => inner ℝ (e 0 + e (idx y)) f

theorem norm_e (n : ℕ) : ‖e n‖ = 1 := orth.1 n

theorem norm_e0_add (m : ℕ) (hm : m ≠ 0) : ‖e 0 + e m‖ = Real.sqrt 2 := by
  have h0 : inner ℝ (e 0) (e m) = 0 := orth.2 (Ne.symm hm)
  have hsq : ‖e 0 + e m‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, h0, norm_e, norm_e]; norm_num
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem idx_ne (y : E1) : idx y ≠ 0 := by unfold idx; omega

theorem bound (f : HH) (y : E1) : ‖gfun f y‖ ≤ Real.sqrt 2 * ‖f‖ := by
  unfold gfun
  rw [Real.norm_eq_abs, ← norm_e0_add _ (idx_ne y)]
  exact abs_real_inner_le_norm _ _

theorem meas (f : HH) : Measurable (gfun f) := by
  have h1 : Measurable idx := by
    unfold idx
    exact (measurable_norm.nat_floor).add_const 1
  exact (measurable_from_top (f := fun m : ℕ => inner ℝ (e 0 + e m) f)).comp h1

theorem memg (f : HH) : MemLp (gfun f) ⊤ (volume : Measure E1) :=
  memLp_top_of_bound (meas f).aestronglyMeasurable (Real.sqrt 2 * ‖f‖)
    (ae_of_all _ (bound f))

noncomputable def Tl : HH →ₗ[ℝ] Lp ℝ ⊤ (volume : Measure E1) where
  toFun f := (memg f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ (fun y => by simp [gfun, inner_add_right])
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ (fun y => by simp [gfun, inner_smul_right])

theorem Tl_norm_le (f : HH) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖gfun f y‖ ≤ C) :
    ‖Tl f‖ ≤ C := by
  show ‖(memg f).toLp _‖ ≤ C
  rw [Lp.norm_toLp, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound (ae_of_all _ hb))

theorem Tl_norm_ge (f : HH) (S : Set E1) (hS : 0 < volume S) (c : ℝ)
    (hc : ∀ y ∈ S, c ≤ |gfun f y|) : c ≤ ‖Tl f‖ := by
  show c ≤ ‖(memg f).toLp _‖
  rw [Lp.norm_toLp, eLpNorm_exponent_top]
  have hae := ae_le_eLpNormEssSup (f := gfun f) (μ := (volume : Measure E1))
  have hfin : eLpNormEssSup (gfun f) volume ≠ ⊤ := by
    have := (memg f).eLpNorm_ne_top
    rwa [eLpNorm_exponent_top] at this
  obtain ⟨y, hyS, hy⟩ : ∃ y ∈ S, ‖gfun f y‖ₑ ≤ eLpNormEssSup (gfun f) volume := by
    by_contra hne
    push Not at hne
    apply hS.ne'
    exact measure_mono_null (fun y hy => not_le.mpr (hne y hy)) (ae_iff.mp hae)
  calc c ≤ |gfun f y| := hc y hyS
    _ = (‖gfun f y‖ₑ).toReal := by rw [← Real.norm_eq_abs]; simp
    _ ≤ _ := ENNReal.toReal_mono hfin hy

noncomputable def T : HH →L[ℝ] Lp ℝ ⊤ (volume : Measure E1) :=
  Tl.mkContinuous (Real.sqrt 2) (fun f =>
    Tl_norm_le f _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (bound f))

theorem T_apply (f : HH) : T f = Tl f := rfl

theorem idx_ball (m : ℕ) (y : E1)
    (hy : y ∈ Metric.ball (EuclideanSpace.single (0 : Fin 1) ((m : ℝ) + 1 / 2)) (1 / 4)) :
    idx y = m + 1 := by
  unfold idx
  congr 1
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hc : ‖EuclideanSpace.single (0 : Fin 1) ((m : ℝ) + 1 / 2)‖ = (m : ℝ) + 1 / 2 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 := abs_norm_sub_norm_le y (EuclideanSpace.single (0 : Fin 1) ((m : ℝ) + 1 / 2))
  rw [hc] at h1
  have h2 := abs_lt.mp (lt_of_le_of_lt h1 hy)
  rw [Nat.floor_eq_iff (norm_nonneg _)]
  constructor <;> linarith [h2.1, h2.2]

theorem ball_pos (m : ℕ) :
    0 < volume (Metric.ball (EuclideanSpace.single (0 : Fin 1) ((m : ℝ) + 1 / 2)) (1 / 4)) :=
  Metric.measure_ball_pos _ _ (by norm_num)

theorem T_big (m : ℕ) : 2 ≤ ‖T (e 0 + e (m + 1))‖ := by
  rw [T_apply]
  apply Tl_norm_ge _ _ (ball_pos m)
  intro y hy
  unfold gfun
  rw [idx_ball m y hy, real_inner_self_eq_norm_sq, norm_e0_add _ (Nat.succ_ne_zero m),
    Real.sq_sqrt (by norm_num)]
  norm_num

theorem T_e0 : ‖T (e 0)‖ ≤ 1 := by
  rw [T_apply]
  apply Tl_norm_le _ _ zero_le_one
  intro y
  unfold gfun
  rw [inner_add_left, real_inner_self_eq_norm_sq, norm_e, orth.2 (idx_ne y)]
  norm_num

theorem T_norm : ‖T‖ = Real.sqrt 2 := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  · have h1 := T_big 0
    have h2 := T.le_opNorm (e 0 + e (0 + 1))
    rw [norm_e0_add _ (by norm_num)] at h2
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := by positivity
    nlinarith

theorem inM (m : ℕ) : ‖T (e 0 + e (m + 1))‖ = ‖T‖ * ‖e 0 + e (m + 1)‖ := by
  apply le_antisymm (T.le_opNorm _)
  rw [T_norm, norm_e0_add _ (Nat.succ_ne_zero m), Real.mul_self_sqrt (by norm_num)]
  exact T_big m

theorem notM : ‖T (e 0)‖ ≠ ‖T‖ * ‖e 0‖ := by
  rw [T_norm, norm_e, mul_one]
  have : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [T_e0]

theorem tend : Filter.Tendsto (fun m : ℕ => toWeakSpace ℝ HH (e 0 + e (m + 1))) Filter.atTop
    (nhds (toWeakSpace ℝ HH (e 0))) := by
  have hinj : Function.Injective (topDualPairing ℝ HH).flip := by
    intro x y hxy
    have h := LinearMap.congr_fun hxy (innerSL ℝ (x - y))
    simp only [LinearMap.flip_apply, topDualPairing_apply, innerSL_apply_apply] at h
    have : inner ℝ (x - y) (x - y) = 0 := by rw [inner_sub_right, h, sub_self]
    rw [real_inner_self_eq_norm_sq] at this
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ hinj).2 ?_
  intro φ
  change Filter.Tendsto (fun m : ℕ => φ (e 0 + e (m + 1))) Filter.atTop (nhds (φ (e 0)))
  let y := (InnerProductSpace.toDual ℝ HH).symm φ
  have hφ : ∀ v, φ v = inner ℝ y v := fun v => by
    simp [y, InnerProductSpace.toDual_symm_apply]
  have hz : Filter.Tendsto (fun m : ℕ => inner ℝ y (e (m + 1))) Filter.atTop (nhds 0) := by
    have hs := orth.inner_products_summable y
    have h0 := hs.tendsto_atTop_zero
    have h1 : Filter.Tendsto (fun i : ℕ => ‖inner ℝ (e i) y‖) Filter.atTop (nhds 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h0
      simp only [Real.sqrt_zero] at this
      refine this.congr fun i => ?_
      simp only [Function.comp, Real.sqrt_sq (norm_nonneg _)]
    have h2 := (tendsto_zero_iff_norm_tendsto_zero.2 h1).comp (Filter.tendsto_add_atTop_nat 1)
    refine h2.congr fun i => ?_
    simp [Function.comp, real_inner_comm]
  have := hz.const_add (inner ℝ y (e 0))
  rw [add_zero] at this
  refine this.congr' (Filter.Eventually.of_forall fun m => ?_) |>.trans ?_
  · show _ = φ (e 0 + e (m + 1))
    rw [hφ, inner_add_right]
  · rw [hφ]

end W285B

open scoped ENNReal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303340.main) := by
  intro h
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hc := h W285B.HH 1 ⊤ one_pos le_top W285B.T
  have hmem : toWeakSpace ℝ W285B.HH (W285B.e 0) ∈
      closure (toWeakSpace ℝ W285B.HH '' {f | ‖W285B.T f‖ = ‖W285B.T‖ * ‖f‖}) :=
    mem_closure_of_tendsto W285B.tend
      (Filter.Eventually.of_forall fun m => ⟨_, W285B.inM m, rfl⟩)
  rw [hc.closure_eq] at hmem
  obtain ⟨f, hf, hfe⟩ := hmem
  have hfe' : f = W285B.e 0 := (toWeakSpace ℝ W285B.HH).injective hfe
  subst hfe'
  exact W285B.notM hf
