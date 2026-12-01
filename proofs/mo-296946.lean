import OMAStatements.S_mo_296946
import Mathlib

noncomputable section

open scoped unitInterval InnerProductSpace ComplexConjugate Polynomial
open scoped BoundedContinuousFunction ENNReal
open MeasureTheory Set Filter Topology

namespace MO296946

abbrev H := Lp ℂ 2 (volume : Measure I)
abbrev toH : C(I, ℂ) →L[ℂ] H := ContinuousMap.toLp 2 (volume : Measure I) ℂ

lemma toH_norm_le : ‖toH‖ ≤ 1 := by
  simpa [measureUnivNNReal] using ContinuousMap.toLp_norm_le (E := ℂ) (volume : Measure I) (p := (2 : ℝ≥0∞)) (𝕜 := ℂ)

lemma toH_dense : DenseRange (toH : C(I, ℂ) → H) :=
  ContinuousMap.toLp_denseRange ℂ (volume : Measure I) ℂ (p := (2 : ℝ≥0∞)) (by simp)

def seg (k : ℕ) : Set I := Subtype.val ⁻¹' Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1))

lemma measurableSet_seg (k : ℕ) : MeasurableSet (seg k) :=
  measurableSet_Ioo.preimage measurable_subtype_coe

def orthoVec (k : ℕ) : H :=
  indicatorConstLp 2 (measurableSet_seg k) (measure_ne_top volume _) (1 : ℂ)

lemma not_finiteDimensional_H : ¬ FiniteDimensional ℂ H := by
  intro hfin
  have hne (k : ℕ) : orthoVec k ≠ 0 := by
    have hk2 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hsub : Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)) ⊆ Icc (0 : ℝ) 1 :=
      fun _ hx => ⟨(by positivity : (0 : ℝ) ≤ 1 / (k + 2)).trans hx.1.le, hx.2.le.trans ((div_le_one (by positivity)).2 (by linarith))⟩
    have hvol : 0 < volume (seg k) := by
      rw [unitInterval.volume_apply, seg, Subtype.image_preimage_coe, inter_eq_right.2 hsub, Real.volume_Ioo]
      simpa [ENNReal.ofReal_pos] using sub_pos.2 hk2
    have hreal : 0 < volume.real (seg k) := ENNReal.toReal_pos hvol.ne' (measure_ne_top volume _)
    intro h0
    have hinner : ⟪orthoVec k, orthoVec k⟫_ℂ ≠ 0 := by
      rw [orthoVec, L2.inner_indicatorConstLp_one_indicatorConstLp_one, inter_self]
      exact Complex.ofReal_ne_zero.2 hreal.ne'
    rw [h0, inner_zero_left] at hinner; exact hinner rfl
  have hpw : Pairwise fun i j : ℕ => ⟪orthoVec i, orthoVec j⟫_ℂ = 0 := by
    intro i j hij
    have hd : ∀ {a b : ℕ}, a < b → ∀ x, x ∈ seg a → x ∈ seg b → False := fun {a b} hlt x ha hb =>
      (ha.1.trans_le (hb.2.le.trans (one_div_le_one_div_of_le (by positivity) (mod_cast Nat.add_le_add_right hlt 1)))).false
    have hdisj : seg i ∩ seg j = ∅ := eq_empty_of_forall_notMem fun x ⟨hi, hj⟩ =>
      (lt_or_gt_of_ne hij).elim (fun h => hd h x hi hj) fun h => hd h x hj hi
    change ⟪orthoVec i, orthoVec j⟫_ℂ = 0
    rw [orthoVec, orthoVec, L2.inner_indicatorConstLp_one_indicatorConstLp_one, hdisj]; simp
  set n := Module.finrank ℂ H + 1
  have hle := (linearIndependent_of_ne_zero_of_inner_eq_zero (fun k : Fin n => hne k)
    fun i j h => hpw (Fin.val_ne_of_ne h)).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

def ker (x : I) : H :=
  indicatorConstLp 2 (measurableSet_Iic (a := x)) (measure_ne_top volume _) (1 : ℂ)

lemma inner_ker_ker (x y : I) : ⟪ker x, ker y⟫_ℂ = min (x : ℝ) (y : ℝ) := by
  rw [ker, ker, L2.inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic,
    Measure.real_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal (min x y).2.1]
  rcases le_total x y with h | h
  · have hc : (x : ℝ) ≤ y := h; simp [min_eq_left h, min_eq_left hc]
  · have hc : (y : ℝ) ≤ x := h; simp [min_eq_right h, min_eq_right hc]

lemma norm_ker_le_one (x : I) : ‖ker x‖ ≤ 1 := by
  have hsq : ‖ker x‖ ^ 2 = (x : ℝ) := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_ker_ker]; simp
  nlinarith [norm_nonneg (ker x), x.2.2]

lemma norm_ker_sub_ker (x y : I) : ‖ker x - ker y‖ = √(dist x y) := by
  symm; rw [Real.sqrt_eq_iff_eq_sq dist_nonneg (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_sub_left, inner_sub_right, inner_sub_right, inner_ker_ker, inner_ker_ker, inner_ker_ker,
    inner_ker_ker, RCLike.re_to_complex]
  simp only [Subtype.dist_eq, Real.dist_eq, Complex.sub_re, Complex.ofReal_re]
  rcases le_total (x : ℝ) (y : ℝ) with h | h
  · rw [min_eq_left h, min_eq_right h, min_self, min_self, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, min_eq_left h, min_self, min_self, abs_of_nonneg (sub_nonneg.2 h)]; ring

lemma continuous_ker : Continuous ker :=
  Metric.continuous_iff.2 fun x ε hε => ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy => by
    rw [dist_eq_norm, norm_ker_sub_ker]; exact (Real.sqrt_lt' hε).2 hy⟩

def V_cont : H →L[ℂ] C(I, ℂ) :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun x => ⟪ker x, f⟫_ℂ, continuous_ker.inner continuous_const⟩
      map_add' f g := by ext x; exact inner_add_right (ker x) f g
      map_smul' c f := by ext x; exact inner_smul_right (ker x) f c }
    1 fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x =>
        (norm_inner_le_norm (ker x) f).trans ((mul_le_mul_of_nonneg_right (norm_ker_le_one x) (norm_nonneg f)).trans_eq (one_mul _))

def V : H →L[ℂ] H := toH.comp V_cont

lemma isCompactOperator_V : IsCompactOperator V := by
  let V_bcf : H →L[ℂ] (I →ᵇ ℂ) :=
    (ContinuousMap.linearIsometryBoundedOfCompact I ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp V_cont
  have hV_bcf : IsCompactOperator V_bcf := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall V_bcf.toLinearMap zero_lt_one).2
      (BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1) _ ?_ ?_)
    · rintro g x ⟨f, hf, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
      exact (norm_inner_le_norm (ker x) f).trans ((mul_le_mul (norm_ker_le_one x) hf (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    · refine Metric.equicontinuous_of_continuity_modulus Real.sqrt (by simpa using Real.continuous_sqrt.tendsto 0) _ fun x y g => ?_
      rcases g with ⟨g, ⟨f, hf, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hf
      change dist ⟪ker x, f⟫_ℂ ⟪ker y, f⟫_ℂ ≤ √(dist x y)
      rw [dist_eq_norm, ← inner_sub_left]
      exact (norm_inner_le_norm _ f).trans (by rw [norm_ker_sub_ker]; exact (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)).trans_eq (mul_one _))
  have hV_eq : (V : H → H) = (BoundedContinuousFunction.toLp 2 (volume : Measure I) ℂ) ∘ V_bcf := by ext f; rfl
  convert hV_bcf.clm_comp (BoundedContinuousFunction.toLp 2 (volume : Measure I) ℂ)
  · rfl

def extI (g : C(I, ℂ)) (t : ℝ) : ℂ := g (Set.projIcc 0 1 zero_le_one t)

lemma continuous_extI (g : C(I, ℂ)) : Continuous (extI g) := g.continuous.comp continuous_projIcc

lemma V_cont_toLp_apply (g : C(I, ℂ)) (x : I) :
    V_cont (toH g) x = ∫ t in (0 : ℝ)..(x : ℝ), extI g t := by
  change ⟪ker x, toH g⟫_ℂ = _
  rw [ker, L2.inner_indicatorConstLp_one]
  have hcongr : ∫ u in Set.Iic x, (ContinuousMap.toLp 2 (volume : Measure I) ℂ g) u ∂volume = ∫ u in Set.Iic x, extI g (u : ℝ) ∂volume := by
    refine setIntegral_congr_ae measurableSet_Iic ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := (volume : Measure I)) (𝕜 := ℂ) g] with u hu _
    rw [hu]; simp [extI, Set.projIcc_val]
  rw [hcongr, ← integral_indicator measurableSet_Iic]
  have hind : (fun u : I => (Set.Iic x).indicator (fun v : I => extI g (v : ℝ)) u) =
      fun u : I => (Set.Iic (x : ℝ)).indicator (extI g) (u : ℝ) := by
    ext u; by_cases hu : u ≤ x <;> simp [hu, Subtype.coe_le_coe]
  have hinter : Icc (0 : ℝ) 1 ∩ Iic (x : ℝ) = Icc 0 (x : ℝ) :=
    ext fun t => ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht => ⟨⟨ht.1, ht.2.trans x.2.2⟩, ht.2⟩⟩
  rw [hind]
  change ∫ u : I, (Set.Iic (x : ℝ)).indicator (extI g) (u : ℝ) ∂(Measure.comap Subtype.val volume) = _
  rw [integral_subtype_comap measurableSet_Icc _, setIntegral_indicator measurableSet_Iic,
    hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le x.2.1]

lemma norm_V_cont_pow_le :
    ∀ (m : ℕ) (f : H) (x : I), ‖V_cont ((V ^ m) f) x‖ ≤ (x : ℝ) ^ m / (m.factorial : ℝ) * ‖f‖
  | 0, f, x => by
    simp only [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact (norm_inner_le_norm (ker x) f).trans ((mul_le_mul_of_nonneg_right (norm_ker_le_one x) (norm_nonneg f)).trans_eq (one_mul _))
  | m + 1, f, x => by
    have ih := norm_V_cont_pow_le m f
    have hpow : (V ^ (m + 1)) f = toH (V_cont ((V ^ m) f)) := by rw [pow_succ']; rfl
    rw [hpow, V_cont_toLp_apply]
    have hmono : ∫ t in (0 : ℝ)..(x : ℝ), ‖extI (V_cont ((V ^ m) f)) t‖ ≤
        ∫ t in (0 : ℝ)..(x : ℝ), (t ^ m / (m.factorial : ℝ) * ‖f‖) :=
      intervalIntegral.integral_mono_on x.2.1 ((continuous_extI _).norm.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => t ^ m / (m.factorial : ℝ) * ‖f‖).intervalIntegrable _ _)
        fun t ht => by
          have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.2.2⟩
          change ‖V_cont ((V ^ m) f) (Set.projIcc 0 1 zero_le_one t)‖ ≤ _
          rw [Set.projIcc_of_mem zero_le_one htI]; exact ih ⟨t, htI⟩
    have : (0 : ℝ) < m.factorial := by positivity
    have : (0 : ℝ) < m + 1 := by positivity
    refine (intervalIntegral.norm_integral_le_integral_norm x.2.1).trans (hmono.trans_eq ?_)
    simp_rw [div_eq_mul_inv, mul_assoc]
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

lemma norm_V_pow_succ_le (m : ℕ) : ‖V ^ (m + 1)‖ ≤ 1 / (m.factorial : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have hpow : (V ^ (m + 1)) f = toH (V_cont ((V ^ m) f)) := by rw [pow_succ']; rfl
  have hc : ‖V_cont ((V ^ m) f)‖ ≤ 1 / (m.factorial : ℝ) * ‖f‖ :=
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => (norm_V_cont_pow_le m f x).trans <| by
      rw [← one_pow m]; exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ x.2.1 x.2.2 m) (by positivity)) (norm_nonneg f)
  rw [hpow]
  exact (ContinuousLinearMap.le_opNorm toH _).trans ((mul_le_mul toH_norm_le hc (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

lemma re_inner_V_nonneg (f : H) : 0 ≤ Complex.re ⟪V f, f⟫_ℂ := by
  have hlp (g : C(I, ℂ)) : 0 ≤ Complex.re ⟪V (toH g), toH g⟫_ℂ := by
    let F : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, extI g t
    have hFd (u : ℝ) : HasDerivAt F (extI g u) u :=
      intervalIntegral.integral_hasDerivAt_right ((continuous_extI g).intervalIntegrable _ _)
        ((continuous_extI g).stronglyMeasurableAtFilter _ _) (continuous_extI g).continuousAt
    have hFc : Continuous F := continuous_iff_continuousAt.2 fun u => (hFd u).continuousAt
    have hci : Continuous fun u : ℝ => ⟪F u, extI g u⟫_ℂ + ⟪extI g u, F u⟫_ℂ :=
      (hFc.inner (continuous_extI g)).add ((continuous_extI g).inner hFc)
    have hFTC : ∫ u in (0 : ℝ)..1, (⟪F u, extI g u⟫_ℂ + ⟪extI g u, F u⟫_ℂ) = ((‖F 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (hFd u).inner ℂ (hFd u))
        (hci.intervalIntegrable 0 1), show F 0 = 0 from intervalIntegral.integral_same,
        inner_zero_left, sub_zero, inner_self_eq_norm_sq_to_K]; norm_cast
    have hex (u : I) : extI g u = g u := by simp [extI, Set.projIcc_val]
    have h1 : ⟪V (toH g), toH g⟫_ℂ = ∫ u : I, ⟪F u, extI g u⟫_ℂ ∂volume := by
      change ⟪toH (V_cont (toH g)), toH g⟫_ℂ = _
      rw [ContinuousMap.inner_toLp]
      exact integral_congr_ae (ae_of_all _ fun u => by dsimp only; rw [V_cont_toLp_apply g u, hex, RCLike.inner_apply, mul_comm])
    have h2 : ⟪toH g, V (toH g)⟫_ℂ = ∫ u : I, ⟪extI g u, F u⟫_ℂ ∂volume := by
      change ⟪toH g, toH (V_cont (toH g))⟫_ℂ = _
      rw [ContinuousMap.inner_toLp]
      exact integral_congr_ae (ae_of_all _ fun u => by dsimp only; rw [V_cont_toLp_apply g u, hex, RCLike.inner_apply, mul_comm])
    have hsum : ⟪V (toH g), toH g⟫_ℂ + ⟪toH g, V (toH g)⟫_ℂ = ((‖F 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, h2, ← integral_add
        (((hFc.inner (continuous_extI g)).comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((((continuous_extI g).inner hFc).comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _))]
      change ∫ u : I, (⟪F u, extI g u⟫_ℂ + ⟪extI g u, F u⟫_ℂ) ∂(Measure.comap Subtype.val volume) = _
      rw [integral_subtype_comap (s := Icc (0 : ℝ) 1) measurableSet_Icc
        (fun u : ℝ => ⟪F u, extI g u⟫_ℂ + ⟪extI g u, F u⟫_ℂ),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hFTC]
    have hre := congrArg Complex.re hsum
    rw [show ⟪toH g, V (toH g)⟫_ℂ = starRingEnd ℂ ⟪V (toH g), toH g⟫_ℂ from (inner_conj_symm _ _).symm,
      Complex.add_conj, Complex.ofReal_re, Complex.ofReal_re] at hre
    linarith [sq_nonneg ‖F 1‖]
  refine (isClosed_le continuous_const (Complex.continuous_re.comp (V.continuous.inner continuous_id))).closure_subset_iff.2 ?_
    (by rw [toH_dense.closure_range]; trivial : f ∈ closure (range toH))
  rintro _ ⟨g, rfl⟩; exact hlp g

def neumannTerm (j k : ℕ) : H →L[ℂ] H := (-(j : ℂ) • V) ^ k

lemma summable_neumann (j : ℕ) : Summable (neumannTerm j) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (j : ℝ)).mul_left (j : ℝ)) fun m => ?_
  rw [neumannTerm, smul_pow, norm_smul, Complex.norm_pow, _root_.norm_neg, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (norm_V_pow_succ_le m) (by positivity)).trans_eq (by rw [pow_succ']; ring)

def unitOp (j : ℕ) : (H →L[ℂ] H)ˣ :=
  let S : H →L[ℂ] H := ∑' k : ℕ, neumannTerm j k
  have hhs : HasSum (neumannTerm j) S := (summable_neumann j).hasSum
  have hsh : HasSum (fun k => neumannTerm j (k + 1)) (S - 1) := by
    simpa [neumannTerm, pow_zero] using (hasSum_nat_add_iff' 1).2 hhs
  have hl : (1 + (j : ℂ) • V) * S = 1 := by
    have hm : HasSum (fun k => neumannTerm j (k + 1)) ((-(j : ℂ) • V) * S) := by
      simpa [neumannTerm, pow_succ'] using ContinuousLinearMap.hasSum (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (-(j : ℂ) • V)) hhs
    rw [add_mul, one_mul, show (j : ℂ) • V * S = -((-(j : ℂ) • V) * S) by rw [neg_smul, neg_mul, neg_neg],
      hm.unique hsh]; abel
  have hr : S * (1 + (j : ℂ) • V) = 1 := by
    have hmul : HasSum (fun k => neumannTerm j k * (-(j : ℂ) • V)) (S * (-(j : ℂ) • V)) :=
      ContinuousLinearMap.hasSum ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (-(j : ℂ) • V)) hhs
    have hsum_eq : (fun k => neumannTerm j k * (-(j : ℂ) • V)) = fun k => neumannTerm j (k + 1) := by
      ext k; simp [neumannTerm, pow_succ]
    rw [hsum_eq] at hmul
    rw [mul_add, mul_one, show S * (j : ℂ) • V = -(S * (-(j : ℂ) • V)) by rw [neg_smul, mul_neg, neg_neg],
      hmul.unique hsh]; abel
  ⟨1 + (j : ℂ) • V, S, hl, hr⟩

def invU (j : ℕ) : H →L[ℂ] H := (((unitOp j)⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)

lemma unitOp_mul_invU (j : ℕ) : (1 + (j : ℂ) • V) * invU j = 1 := by
  change ((unitOp j : H →L[ℂ] H) * ((unitOp j)⁻¹ : (H →L[ℂ] H)ˣ)) = 1; simp

lemma norm_invU_le_one (j : ℕ) : ‖invU j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]; set v := invU j w
  have hwu : (1 + (j : ℂ) • V) v = w := by simpa [v] using congrArg (· w) (unitOp_mul_invU j)
  have hsq : ‖v‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
    calc ‖v‖ ^ 2 = Complex.re ⟪v, v⟫_ℂ := by rw [← RCLike.re_to_complex, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      _ ≤ Complex.re ⟪v, v⟫_ℂ + j * Complex.re ⟪V v, v⟫_ℂ :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (re_inner_V_nonneg v))
      _ = Complex.re ⟪w, v⟫_ℂ := by rw [← hwu]; simp [inner_add_left, inner_smul_left]
      _ ≤ ‖w‖ * ‖v‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm w v)
  rcases eq_or_lt_of_le (norm_nonneg v) with hv | hv
  · rw [← hv]; exact norm_nonneg w
  · nlinarith

def T (j : ℕ) : H →L[ℂ] H := ((j : ℂ) • V) * invU j

lemma T_isCompact (j : ℕ) : IsCompactOperator (T j) :=
  (isCompactOperator_V.smul (j : ℂ)).comp_clm (invU j)

lemma T_eq_one_sub (j : ℕ) : T j = 1 - invU j := by
  calc T j = ((1 + (j : ℂ) • V) - 1) * invU j := by simp [T]
    _ = 1 - invU j := by rw [sub_mul, one_mul, unitOp_mul_invU]

lemma commute_V_invU (j : ℕ) : Commute V (invU j) :=
  ((Commute.one_right V).add_right ((Commute.refl V).smul_right (j : ℂ)) : Commute V (unitOp j : H →L[ℂ] H)).units_inv_right

lemma T_comm (i j : ℕ) : T i * T j = T j * T i := by
  have hc : Commute (unitOp i : H →L[ℂ] H) (unitOp j : H →L[ℂ] H) :=
    (Commute.one_left _).add_left (((Commute.one_right V).add_right ((Commute.refl V).smul_right (j : ℂ))).smul_left (i : ℂ))
  have hu : Commute (unitOp i) (unitOp j) := Units.ext hc.eq
  have hi : invU i * invU j = invU j * invU i := congrArg Units.val hu.inv_inv.eq
  rw [T_eq_one_sub i, T_eq_one_sub j]; simp only [sub_mul, mul_sub, one_mul, mul_one, hi]; abel

lemma T_quasinilpotent (j : ℕ) : Tendsto (fun n : ℕ => ‖T j ^ n‖ ^ ((n : ℝ)⁻¹)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set C : ℝ := max j 1; set M : ℝ := 2 * C / ε
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz : Tendsto (fun m : ℕ => C * (M ^ m / m.factorial)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (Real.summable_pow_div_factorial M).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz (ε / 2) (half_pos hε)
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hNm := hN m (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNm
  have hcomm : Commute ((j : ℂ) • invU j) V := (commute_V_invU j).symm.smul_left (j : ℂ)
  have hTpow : T j ^ (m + 1) = ((j : ℂ) • invU j) ^ (m + 1) * V ^ (m + 1) := by
    rw [show T j = ((j : ℂ) • invU j) * V by rw [T, smul_mul_assoc, (commute_V_invU j).eq, ← smul_mul_assoc], hcomm.mul_pow]
  have hnf : ‖((j : ℂ) • invU j) ^ (m + 1)‖ ≤ (j : ℝ) ^ (m + 1) :=
    (norm_pow_le' _ (Nat.succ_pos m)).trans <| pow_le_pow_left₀ (norm_nonneg _)
      (by rw [norm_smul, Complex.norm_natCast]; exact (mul_le_mul_of_nonneg_left (norm_invU_le_one j) (Nat.cast_nonneg j)).trans_eq (mul_one _)) _
  have hTn : ‖T j ^ (m + 1)‖ ≤ (ε / 2) ^ (m + 1) := by
    calc ‖T j ^ (m + 1)‖ ≤ ‖((j : ℂ) • invU j) ^ (m + 1)‖ * ‖V ^ (m + 1)‖ := hTpow ▸ norm_mul_le _ _
      _ ≤ (j : ℝ) ^ (m + 1) * (1 / m.factorial) := mul_le_mul hnf (norm_V_pow_succ_le m) (norm_nonneg _) (by positivity)
      _ ≤ C ^ (m + 1) * (1 / m.factorial) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg j) (le_max_left _ _) _) (by positivity)
      _ = C * (M ^ m / m.factorial) * (ε / 2) ^ m := by
        rw [pow_succ', show C = M * (ε / 2) by dsimp [M]; field_simp, mul_pow]; ring
      _ ≤ (ε / 2) * (ε / 2) ^ m := mul_le_mul_of_nonneg_right hNm.le (by positivity)
      _ = (ε / 2) ^ (m + 1) := (pow_succ' _ _).symm
  have hrp : ‖T j ^ (m + 1)‖ ^ (((m + 1 : ℕ) : ℝ)⁻¹) ≤ ε / 2 :=
    (Real.rpow_le_rpow (norm_nonneg _) hTn (by positivity)).trans_eq <| by
      rw [← Real.rpow_natCast (ε / 2) (m + 1), ← Real.rpow_mul (half_pos hε).le,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)), Real.rpow_one]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hrp.trans_lt (half_lt_self hε)

lemma V_toLp_of_hasDerivAt (F F' : ℝ → ℂ) (FC FC' : C(I, ℂ))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t) (hF'cont : Continuous F')
    (hF0 : F 0 = 0) (hFC : ∀ x : I, FC x = F x) (hFC' : ∀ x : I, FC' x = F' x) :
    V (toH FC') = toH FC := by
  have hcont : V_cont (toH FC') = FC := by
    ext x; rw [V_cont_toLp_apply, hFC x]
    have hc : ∫ t in (0 : ℝ)..(x : ℝ), extI FC' t = ∫ t in (0 : ℝ)..(x : ℝ), F' t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le x.2.1] at ht
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.2.2⟩
        change FC' (Set.projIcc 0 1 zero_le_one t) = F' t
        rw [Set.projIcc_of_mem zero_le_one htI, hFC' ⟨t, htI⟩]
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := F')
      (fun t ht => hderiv t (by rw [Set.uIcc_of_le x.2.1] at ht; exact ⟨ht.1, ht.2.trans x.2.2⟩))
      (hF'cont.intervalIntegrable 0 (x : ℝ)), hF0, sub_zero]
  exact congrArg toH hcont

lemma const_approx_range_V (c : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : H, ‖V d - toH (ContinuousMap.const I c)‖ < ε := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (‖c‖ ^ 2 / ε ^ 2)
  set m := m₀ + 1
  have hm_ineq : ‖c‖ ^ 2 / (2 * (m : ℝ) + 1) < ε ^ 2 := by
    have hlt : ‖c‖ ^ 2 / ε ^ 2 < 2 * (m : ℝ) + 1 := hm₀.trans (by push_cast [m]; linarith)
    rw [div_lt_iff₀ (by positivity)] at hlt ⊢; linarith
  let R : C(I, ℂ) := ⟨fun x => c * (1 - (x : ℂ)) ^ m, by fun_prop⟩
  let R' : C(I, ℂ) := ⟨fun x => c * m * (1 - (x : ℂ)) ^ (m - 1), by fun_prop⟩
  have hRd : V (toH R') = toH (ContinuousMap.const I c - R) := by
    refine V_toLp_of_hasDerivAt (fun t => c * (1 - (1 - (t : ℂ)) ^ m))
      (fun t => c * m * (1 - (t : ℂ)) ^ (m - 1)) _ R' (fun t _ => ?_) (by fun_prop) (by simp)
      (fun x => by simp [R, mul_sub]) fun _ => rfl
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) - (s : ℂ)) (-1) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_sub (1 : ℂ)
    have hd := ((h1.pow m).const_sub (1 : ℂ)).const_mul c
    rwa [show c * -(↑m * (1 - (t : ℂ)) ^ (m - 1) * -1) = c * m * (1 - (t : ℂ)) ^ (m - 1) by ring] at hd
  have hRsq : ‖toH R‖ ^ 2 = ‖c‖ ^ 2 / (2 * (m : ℝ) + 1) := by
    have hi : ⟪toH R, toH R⟫_ℂ = ∫ x : I, ((‖c‖ ^ 2 * (1 - (x : ℝ)) ^ (2 * m) : ℝ) : ℂ) ∂volume := by
      rw [ContinuousMap.inner_toLp]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Complex.mul_conj, Complex.ofReal_inj]
      rw [Complex.normSq_eq_norm_sq, show R x = c * (((1 - (x : ℝ) : ℝ) : ℂ)) ^ m by
        change c * (1 - (x : ℂ)) ^ m = _; congr 2; push_cast; ring,
        norm_mul, norm_pow, Complex.norm_real, mul_pow, Real.norm_of_nonneg (sub_nonneg.2 x.2.2),
        ← pow_mul, mul_comm m 2]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, hi]
    change Complex.re (∫ x : I, ((‖c‖ ^ 2 * (1 - (x : ℝ)) ^ (2 * m) : ℝ) : ℂ) ∂(Measure.comap Subtype.val volume)) = _
    rw [integral_subtype_comap (s := Icc (0 : ℝ) 1) measurableSet_Icc
      (fun x : ℝ => ((‖c‖ ^ 2 * (1 - x) ^ (2 * m) : ℝ) : ℂ)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_ofReal, Complex.ofReal_re, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (2 * m)) 1, sub_zero, sub_self,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast; ring
  refine ⟨toH R', ?_⟩
  rw [hRd, map_sub, sub_sub_cancel_left, norm_neg]
  nlinarith [norm_nonneg (toH R)]

def polyC (p q : ℝ[X]) : C(I, ℂ) :=
  ⟨fun x => ((p.eval (x : ℝ) : ℝ) : ℂ) + Complex.I * ((q.eval (x : ℝ) : ℝ) : ℂ),
    (Complex.continuous_ofReal.comp (p.continuous.comp continuous_subtype_val)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (q.continuous.comp continuous_subtype_val)))⟩

lemma dense_range_V (v : H) (δ : ℝ) (hδ : 0 < δ) : ∃ g : H, ‖V g - v‖ < δ := by
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 (by rw [toH_dense.closure_range]; trivial : v ∈ closure (range toH)) (δ / 4) (by linarith)
  rw [dist_comm, dist_eq_norm] at hf
  let fRe : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 fRe (δ / 8) (by linarith)
  obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap 0 1 fIm (δ / 8) (by linarith)
  have hPf : ‖toH (polyC p q) - toH f‖ < δ / 4 := by
    rw [← map_sub]
    have hsup : ‖polyC p q - f‖ ≤ ‖p.toContinuousMapOn (Icc 0 1) - fRe‖ + ‖q.toContinuousMapOn (Icc 0 1) - fIm‖ :=
      (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
        have hd : polyC p q x - f x = ((p.eval (x : ℝ) - fRe x : ℝ) : ℂ) + Complex.I * ((q.eval (x : ℝ) - fIm x : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [polyC, fRe, fIm]
        change ‖polyC p q x - f x‖ ≤ _; rw [hd]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real]; exact ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Icc 0 1) - fRe) x
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact ContinuousMap.norm_coe_le_norm (q.toContinuousMapOn (Icc 0 1) - fIm) x
    exact (ContinuousLinearMap.le_opNorm toH _).trans_lt ((mul_le_mul_of_nonneg_right toH_norm_le (norm_nonneg _)).trans_lt (by linarith))
  have hVp : V (toH (polyC p.derivative q.derivative)) = toH (polyC p q) - toH (ContinuousMap.const I (polyC p q 0)) := by
    rw [← map_sub]
    refine V_toLp_of_hasDerivAt (fun t => ((p.eval t : ℝ) : ℂ) + Complex.I * ((q.eval t : ℝ) : ℂ) - polyC p q 0)
      (fun t => ((p.derivative.eval t : ℝ) : ℂ) + Complex.I * ((q.derivative.eval t : ℝ) : ℂ))
      (polyC p q - ContinuousMap.const I (polyC p q 0)) (polyC p.derivative q.derivative)
      (fun t _ => (((p.hasDerivAt t).ofReal_comp).add (((q.hasDerivAt t).ofReal_comp).const_mul Complex.I)).sub_const _)
      (by fun_prop) (by simp [polyC])
      (fun _ => rfl) fun _ => rfl
  obtain ⟨d, hd⟩ := const_approx_range_V (polyC p q 0) (δ / 4) (by linarith)
  refine ⟨toH (polyC p.derivative q.derivative) + d, ?_⟩
  rw [map_add, hVp, show toH (polyC p q) - toH (ContinuousMap.const I (polyC p q 0)) + V d - v =
    (V d - toH (ContinuousMap.const I (polyC p q 0))) + ((toH (polyC p q) - toH f) + (toH f - v)) by abel]
  have h1 := norm_add_le (V d - toH (ContinuousMap.const I (polyC p q 0))) ((toH (polyC p q) - toH f) + (toH f - v))
  have h2 := norm_add_le (toH (polyC p q) - toH f) (toH f - v)
  linarith

lemma T_strong_conv (v : H) : Tendsto (fun j : ℕ => T j v) atTop (nhds v) := by
  have hiV (g : H) : Tendsto (fun j : ℕ => invU j (V g)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖g‖ / ε)
    refine ⟨max N 1, fun j hj => ?_⟩
    have hj1 : 1 ≤ j := (le_max_right N 1).trans hj
    have hjN : N ≤ j := (le_max_left N 1).trans hj
    have hm : (j : ℝ) * ‖invU j (V g)‖ ≤ 2 * ‖g‖ := by
      have he : (j : ℂ) • invU j (V g) = T j g := by
        change (j : ℂ) • ((invU j * V) g) = _; rw [← (commute_V_invU j).eq]; rfl
      have h1 : (j : ℝ) * ‖invU j (V g)‖ = ‖g - invU j g‖ := by
        rw [← Complex.norm_natCast j, ← norm_smul, he, T_eq_one_sub]; rfl
      rw [h1]
      exact (norm_sub_le _ _).trans ((add_le_add le_rfl ((ContinuousLinearMap.le_opNorm (invU j) g).trans
        (mul_le_mul_of_nonneg_right (norm_invU_le_one j) (norm_nonneg g)))).trans_eq (by ring))
    rw [dist_zero_right]
    have hlt : 2 * ‖g‖ < ε * j := ((div_lt_iff₀ hε).1 (hN.trans_le (Nat.cast_le.2 hjN))).trans_eq (mul_comm _ _)
    have : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
    nlinarith
  have hi0 : Tendsto (fun j : ℕ => invU j v) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨g, hg⟩ := dense_range_V v (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hiV g) (ε / 2) (half_pos hε)
    refine ⟨N, fun j hj => ?_⟩
    rw [dist_zero_right, show invU j v = invU j (v - V g) + invU j (V g) by rw [← map_add, sub_add_cancel]]
    have h1 : ‖invU j (v - V g)‖ ≤ ‖v - V g‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right (norm_invU_le_one j) (norm_nonneg _)).trans_eq (one_mul _))
    exact (norm_add_le _ _).trans_lt ((add_lt_add (h1.trans_lt (by simpa [norm_sub_rev] using hg))
      (by simpa [dist_zero_right] using hN j hj)).trans_eq (add_halves ε))
  have hsub : (fun j : ℕ => T j v) = fun j : ℕ => v - invU j v := funext fun j => by rw [T_eq_one_sub]; rfl
  rw [hsub]; simpa using tendsto_const_nhds.sub hi0

end MO296946

theorem OMA.solution : type_of% @OMA.S_mo_296946.main := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact ⟨MO296946.H, inferInstance, inferInstance, inferInstance, inferInstance,
    MO296946.not_finiteDimensional_H, MO296946.T, MO296946.T_isCompact,
    MO296946.T_quasinilpotent, MO296946.T_comm, MO296946.T_strong_conv⟩
