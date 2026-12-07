import OMAStatements.S_mo_357028
-- Credit: @hooplajoop
-- Proof: split u(x,y) = v(y) + w(x,y) with v the x-average. The 1D Poincare inequalities
-- (Dirichlet, Neumann, periodic zero-mean) follow from Parseval on an interval
-- (hasSum_sq_fourierCoeffOn) plus integration by parts for Fourier coefficients.

open MeasureTheory Real

namespace OMA.S_mo_357028

lemma memLp_of_cont {a b : ℝ} {φ : ℝ → ℂ} (hφ : Continuous φ) :
    MemLp φ 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hφ.continuousOn
  refine MemLp.of_bound hφ.aestronglyMeasurable C ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  exact hC x (Set.Ioc_subset_Icc_self hx)

lemma wirtinger {a b : ℝ} (hab : a < b) {F G : ℝ → ℝ} (hG : Continuous G)
    (hF : ∀ x, HasDerivAt F (G x) x) (hper : F a = F b) (hmean : ∫ x in a..b, F x = 0) :
    (2 * π / (b - a)) ^ 2 * ∫ x in a..b, F x ^ 2 ≤ ∫ x in a..b, G x ^ 2 := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  set Fc : ℝ → ℂ := fun x => (F x : ℂ) with hFcdef
  set Gc : ℝ → ℂ := fun x => (G x : ℂ) with hGcdef
  have hFcc : Continuous Fc := Complex.continuous_ofReal.comp hFc
  have hGcc : Continuous Gc := Complex.continuous_ofReal.comp hG
  have hsF := hasSum_sq_fourierCoeffOn hab (memLp_of_cont (a := a) (b := b) hFcc)
  have hsG := hasSum_sq_fourierCoeffOn hab (memLp_of_cont (a := a) (b := b) hGcc)
  have hnF : ∀ x, ‖Fc x‖ ^ 2 = F x ^ 2 := fun x => by simp [Fc, Complex.norm_real, sq_abs]
  have hnG : ∀ x, ‖Gc x‖ ^ 2 = G x ^ 2 := fun x => by simp [Gc, Complex.norm_real, sq_abs]
  simp only [hnF, hnG, smul_eq_mul] at hsF hsG
  have hba : 0 < b - a := by linarith
  have key : ∀ n : ℤ, (2 * π / (b - a)) ^ 2 * ‖fourierCoeffOn hab Fc n‖ ^ 2 ≤
      ‖fourierCoeffOn hab Gc n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have : fourierCoeffOn hab Fc 0 = 0 := by
        rw [fourierCoeffOn_eq_integral]
        simp only [neg_zero, fourier_zero, one_smul]
        rw [intervalIntegral.integral_ofReal, hmean]
        simp
      rw [this]; simp
    · have h := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => (hF x).ofReal_comp)
        (hGcc.intervalIntegrable a b)
      have h0 : Fc b - Fc a = 0 := by simp [Fc, hper]
      rw [h0, mul_zero, zero_sub] at h
      have hnorm : ‖fourierCoeffOn hab Fc n‖ =
          (b - a) / (2 * π * |(n : ℝ)|) * ‖fourierCoeffOn hab Gc n‖ := by
        have hb : ‖(b : ℂ) - a‖ = b - a := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hba]
        rw [h]
        simp only [hb, norm_mul, norm_div, norm_neg, norm_one, Complex.norm_I, Complex.norm_real,
          Complex.norm_ofNat, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos pi_pos]
        ring
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ n ^ 2 := by
          have := Int.one_le_abs hn
          nlinarith [abs_mul_abs_self n, sq_abs n]
        exact_mod_cast this
      rw [hnorm]
      have habs : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
      have hnpos : 0 < |(n : ℝ)| := by positivity
      rw [mul_pow, div_pow, div_pow, mul_pow, mul_pow, habs]
      have hpi := pi_pos
      have hn0 : (n : ℝ) ^ 2 ≠ 0 := by positivity
      calc _ = ‖fourierCoeffOn hab Gc n‖ ^ 2 / (n : ℝ) ^ 2 := by
            field_simp
        _ ≤ _ := div_le_self (sq_nonneg _) hn1
  have := hasSum_le key (hsF.mul_left _) hsG
  have hinv : 0 < (b - a)⁻¹ := inv_pos.2 hba
  nlinarith [this]


lemma periodic_poincare {v v' : ℝ → ℝ} (hv' : Continuous v') (hv : ∀ x, HasDerivAt v (v' x) x)
    (h01 : v 0 = v 1) (hmean : ∫ x in (0:ℝ)..1, v x = 0) :
    2 * π ^ 2 * ∫ x in (0:ℝ)..1, v x ^ 2 ≤ ∫ x in (0:ℝ)..1, v' x ^ 2 := by
  have h := wirtinger (a := 0) (b := 1) one_pos hv' hv h01 hmean
  have h0 : 0 ≤ ∫ x in (0:ℝ)..1, v x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
  have hp : 0 ≤ π ^ 2 := sq_nonneg _
  norm_num at h
  nlinarith

lemma split_neg {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ x in (-1:ℝ)..1, φ x = (∫ x in (0:ℝ)..1, φ x) + ∫ x in (0:ℝ)..1, φ (-x) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hφ.intervalIntegrable (-1) 0)
    (hφ.intervalIntegrable 0 1), intervalIntegral.integral_comp_neg]
  simp only [neg_zero]
  ring

lemma dirichlet_poincare {f f' : ℝ → ℝ} (hf' : Continuous f') (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (h1 : f 1 = 0) :
    π ^ 2 * ∫ x in (0:ℝ)..1, f x ^ 2 ≤ ∫ x in (0:ℝ)..1, f' x ^ 2 := by
  set F : ℝ → ℝ := fun t => if 0 ≤ t then f t else -f (-t) with hFdef
  set G : ℝ → ℝ := fun t => f' |t| with hGdef
  have hG : Continuous G := hf'.comp continuous_abs
  have hFpos : ∀ t, 0 ≤ t → F t = f t := fun t ht => if_pos ht
  have hFneg : ∀ t, t ≤ 0 → F t = -f (-t) := by
    intro t ht
    by_cases h : 0 ≤ t
    · have : t = 0 := le_antisymm ht h
      subst this; simp [F, h0]
    · simp [F, h]
  have hneg : ∀ t, HasDerivAt (fun s => -f (-s)) (f' (-t)) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have := (HasDerivAt.comp (h := fun s : ℝ => -s) t (hf (-t)) h2).neg
    simp only [Function.comp_def, mul_neg, mul_one, neg_neg] at this
    exact this
  have d1 : ∀ t, 0 ≤ t → HasDerivWithinAt F (f' t) (Set.Ici 0) t := fun t ht =>
    (hf t).hasDerivWithinAt.congr (fun s hs => hFpos s hs) (hFpos t ht)
  have d2 : ∀ t, t ≤ 0 → HasDerivWithinAt F (f' (-t)) (Set.Iic 0) t := fun t ht =>
    (hneg t).hasDerivWithinAt.congr (fun s hs => hFneg s hs) (hFneg t ht)
  have hF : ∀ t, HasDerivAt F (G t) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have := (d2 t ht.le).hasDerivAt (Iic_mem_nhds ht)
      simpa [G, abs_of_neg ht] using this
    · subst ht
      have d2' := d2 0 le_rfl
      rw [neg_zero] at d2'
      have := (d1 0 le_rfl).union d2'
      simp only [Set.Ici_union_Iic, hasDerivWithinAt_univ] at this
      simpa [G] using this
    · have := (d1 t ht.le).hasDerivAt (Ici_mem_nhds ht)
      simpa [G, abs_of_pos ht] using this
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hper : F (-1) = F 1 := by
    rw [hFneg _ (by norm_num), hFpos _ zero_le_one]; simp [h1]
  have hmean : ∫ x in (-1:ℝ)..1, F x = 0 := by
    rw [split_neg hFc]
    have e1 : ∫ x in (0:ℝ)..1, F x = ∫ x in (0:ℝ)..1, f x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le zero_le_one] at hx; exact hFpos x hx.1
    have e2 : ∫ x in (0:ℝ)..1, F (-x) = ∫ x in (0:ℝ)..1, -f x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [hFneg _ (by linarith [hx.1]), neg_neg]
    rw [e1, e2, intervalIntegral.integral_neg]; ring
  have hW := wirtinger (a := -1) (b := 1) (by norm_num) hG hF hper hmean
  rw [split_neg (by fun_prop : Continuous fun x => F x ^ 2),
    split_neg (by fun_prop : Continuous fun x => G x ^ 2)] at hW
  have e1 : ∫ x in (0:ℝ)..1, F x ^ 2 = ∫ x in (0:ℝ)..1, f x ^ 2 :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx; simp only [hFpos x hx.1]
  have e2 : ∫ x in (0:ℝ)..1, F (-x) ^ 2 = ∫ x in (0:ℝ)..1, f x ^ 2 :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp only [hFneg _ (by linarith [hx.1] : -x ≤ 0), neg_neg, neg_sq]
  have e3 : ∫ x in (0:ℝ)..1, G (-x) ^ 2 = ∫ x in (0:ℝ)..1, f' x ^ 2 :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp only [G, abs_neg, abs_of_nonneg hx.1]
  have e4 : ∫ x in (0:ℝ)..1, G x ^ 2 = ∫ x in (0:ℝ)..1, f' x ^ 2 :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp only [G, abs_of_nonneg hx.1]
  rw [e1, e2, e3, e4] at hW
  have : (2 * π / (1 - -1)) = π := by ring
  rw [this] at hW
  linarith

lemma neumann_poincare {f f' : ℝ → ℝ} (hf' : Continuous f') (hf : ∀ x, HasDerivAt f (f' x) x)
    (hmean : ∫ x in (0:ℝ)..1, f x = 0) :
    π ^ 2 * ∫ x in (0:ℝ)..1, f x ^ 2 ≤ ∫ x in (0:ℝ)..1, f' x ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  set g : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, f t with hgdef
  have hg : ∀ x, HasDerivAt g (f x) x := fun x => (hfc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hD := dirichlet_poincare hfc hg (by simp [g]) (by simpa [g] using hmean)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun x _ => hf x) (fun x _ => hg x) (hf'.intervalIntegrable 0 1) (hfc.intervalIntegrable 0 1)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simpa [g] using hmean
  rw [hg0, hg1, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hp : 0 < π ^ 2 := by positivity
  have pt : ∀ x, -(f' x * g x) ≤ π ^ 2 / 2 * g x ^ 2 + 1 / (2 * π ^ 2) * f' x ^ 2 := by
    intro x
    have e : π ^ 2 / 2 * g x ^ 2 + 1 / (2 * π ^ 2) * f' x ^ 2 + f' x * g x =
        (π ^ 2 * g x + f' x) ^ 2 / (2 * π ^ 2) := by
      field_simp; ring
    have : 0 ≤ (π ^ 2 * g x + f' x) ^ 2 / (2 * π ^ 2) := by positivity
    linarith
  have hmono : ∫ x in (0:ℝ)..1, -(f' x * g x) ≤
      ∫ x in (0:ℝ)..1, (π ^ 2 / 2 * g x ^ 2 + 1 / (2 * π ^ 2) * f' x ^ 2) :=
    intervalIntegral.integral_mono zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) pt
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hff : ∫ x in (0:ℝ)..1, f x * f x = ∫ x in (0:ℝ)..1, f x ^ 2 := by
    congr 1; ext x; ring
  rw [hff] at hibp
  have h2 : ∫ x in (0:ℝ)..1, f x ^ 2 ≤ 1 / (π ^ 2) * ∫ x in (0:ℝ)..1, f' x ^ 2 := by
    have : 1 / (2 * π ^ 2) * ∫ x in (0:ℝ)..1, f' x ^ 2 =
        (1 / 2) * (1 / π ^ 2 * ∫ x in (0:ℝ)..1, f' x ^ 2) := by ring
    nlinarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp] at h2
  linarith


lemma swap01 {g : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) :
    ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, g x y = ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, g x y := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hI : IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hI.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma cpx {g : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) :
    Continuous fun x => ∫ y in (0:ℝ)..1, g x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1

lemma cpy {g : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) :
    Continuous fun y => ∫ x in (0:ℝ)..1, g x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y x => g x y) (hg.comp continuous_swap) 0 1

lemma slice_x {u : ℝ × ℝ → ℝ} (hd : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun x => u (x, y)) (fderiv ℝ u (x, y) (1, 0)) x :=
  (hd (x, y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

lemma slice_y {u : ℝ × ℝ → ℝ} (hd : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun y => u (x, y)) (fderiv ℝ u (x, y) (0, 1)) y :=
  (hd (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

lemma int_sin_sq : ∫ x in (0:ℝ)..1, sin (π * x) ^ 2 = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) pi_ne_zero, integral_sin_sq]
  simp [field]

lemma int_cos_sq : ∫ x in (0:ℝ)..1, cos (π * x) ^ 2 = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) pi_ne_zero, integral_cos_sq]
  simp [field]

lemma int_cos : ∫ x in (0:ℝ)..1, cos (π * x) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) pi_ne_zero, integral_cos]
  simp

lemma extremal_contDiff : ContDiff ℝ 1 extremal := by
  unfold extremal; fun_prop

lemma extremal_admissible : Admissible extremal := by
  refine ⟨extremal_contDiff, fun x _ => ⟨by simp [extremal], by simp [extremal]⟩, ?_⟩
  simp only [extremal]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, int_cos,
    zero_mul]

lemma extremal_sqNorm : sqNorm extremal = 1 / 4 := by
  simp only [sqNorm, extremal, mul_pow]
  simp_rw [intervalIntegral.integral_const_mul, int_sin_sq, intervalIntegral.integral_mul_const,
    int_cos_sq]
  norm_num

lemma extremal_dx (x y : ℝ) :
    fderiv ℝ extremal (x, y) (1, 0) = -(π * sin (π * x) * sin (π * y)) := by
  have h1 := slice_x (extremal_contDiff.differentiable one_ne_zero) x y
  have h2 := (((hasDerivAt_id' x).const_mul π).cos).mul_const (sin (π * y))
  rw [h1.unique h2]; ring

lemma extremal_dy (x y : ℝ) :
    fderiv ℝ extremal (x, y) (0, 1) = π * cos (π * x) * cos (π * y) := by
  have h1 := slice_y (extremal_contDiff.differentiable one_ne_zero) x y
  have h2 := (((hasDerivAt_id' y).const_mul π).sin).const_mul (cos (π * x))
  rw [h1.unique h2]; ring

lemma extremal_energy : energy extremal = π ^ 2 / 2 := by
  simp only [energy, extremal_dx, extremal_dy]
  have inner : ∀ x : ℝ, ∫ y in (0:ℝ)..1, ((-(π * sin (π * x) * sin (π * y))) ^ 2 +
      (π * cos (π * x) * cos (π * y)) ^ 2) = π ^ 2 / 2 := by
    intro x
    have e : ∀ y : ℝ, (-(π * sin (π * x) * sin (π * y))) ^ 2 +
        (π * cos (π * x) * cos (π * y)) ^ 2 =
        (π * sin (π * x)) ^ 2 * sin (π * y) ^ 2 + (π * cos (π * x)) ^ 2 * cos (π * y) ^ 2 :=
      fun y => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_sin_sq, int_cos_sq]
    have := sin_sq_add_cos_sq (π * x)
    linear_combination (π ^ 2 / 2) * this
  simp_rw [inner]
  simp


lemma poincare2D (u : ℝ × ℝ → ℝ) (hu : Admissible u) : 2 * π ^ 2 * sqNorm u ≤ energy u := by
  obtain ⟨hC1, hbd, hmean⟩ := hu
  have hd : Differentiable ℝ u := hC1.differentiable one_ne_zero
  have hc : Continuous u := hC1.continuous
  have hfc : Continuous (fderiv ℝ u) := hC1.continuous_fderiv one_ne_zero
  set ux : ℝ × ℝ → ℝ := fun p => fderiv ℝ u p (1, 0) with hux
  set uy : ℝ × ℝ → ℝ := fun p => fderiv ℝ u p (0, 1) with huy
  have huxc : Continuous ux := hfc.clm_apply continuous_const
  have huyc : Continuous uy := hfc.clm_apply continuous_const
  have sx : ∀ x y, HasDerivAt (fun x => u (x, y)) (ux (x, y)) x := slice_x hd
  have sy : ∀ x y, HasDerivAt (fun y => u (x, y)) (uy (x, y)) y := slice_y hd
  set v : ℝ → ℝ := fun y => ∫ x in (0:ℝ)..1, u (x, y) with hvdef
  set v' : ℝ → ℝ := fun y => ∫ x in (0:ℝ)..1, uy (x, y) with hv'def
  have hv'c : Continuous v' := cpy (g := fun x y => uy (x, y)) (by fun_prop)
  have hv : ∀ y, HasDerivAt v (v' y) y := by
    intro y
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
      (isCompact_Icc (a := y - 1) (b := y + 1)) |>.exists_bound_of_continuousOn huyc.continuousOn
    have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y x => u (x, y)) (F' := fun y x => uy (x, y)) (x₀ := y) (a := 0) (b := 1)
      (μ := volume) (bound := fun _ => C) (Metric.ball_mem_nhds y one_pos)
      (Filter.Eventually.of_forall fun y' =>
        (by fun_prop : Continuous fun x => u (x, y')).aestronglyMeasurable)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((by fun_prop : Continuous fun x => uy (x, y)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x hx y' hy' => by
        rw [Set.uIoc_of_le zero_le_one] at hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
        exact hC (x, y') ⟨⟨hx.1.le, hx.2⟩, ⟨by linarith, by linarith⟩⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ y' _ => sy x y')
    exact this.2
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun y => (hv y).continuousAt
  have hv0 : v 0 = 0 := by
    simp only [v]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx; exact (hbd x hx).1]
    simp
  have hv1 : v 1 = 0 := by
    simp only [v]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx; exact (hbd x hx).2]
    simp
  have hvm : ∫ y in (0:ℝ)..1, v y = 0 := by
    have e : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, u (x, y) =
        ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, u (x, y) := swap01 (by fun_prop)
    rw [e] at hmean
    exact hmean
  have hP := periodic_poincare hv'c hv (hv0.trans hv1.symm) hvm
  -- Neumann in x
  have hN : π ^ 2 * ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, (u (x, y) - v y) ^ 2 ≤
      ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ux (x, y) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono zero_le_one
      (Continuous.intervalIntegrable ((cpy (g := fun x y => (u (x, y) - v y) ^ 2)
        (by fun_prop)).const_mul _) _ _)
      (Continuous.intervalIntegrable (cpy (g := fun x y => ux (x, y) ^ 2) (by fun_prop)) _ _)
      (fun y => ?_)
    refine neumann_poincare (f := fun x => u (x, y) - v y) (f' := fun x => ux (x, y))
      (by fun_prop) (fun x => (sx x y).sub_const _) ?_
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const]
    simp [v]
  -- Dirichlet in y
  have hD : π ^ 2 * ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (u (x, y) - v y) ^ 2 ≤
      ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (uy (x, y) - v' y) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable ((cpx (g := fun x y => (u (x, y) - v y) ^ 2)
        (by fun_prop)).const_mul _) _ _)
      (Continuous.intervalIntegrable (cpx (g := fun x y => (uy (x, y) - v' y) ^ 2)
        (by fun_prop)) _ _)
      (fun x hx => ?_)
    exact dirichlet_poincare (f := fun y => u (x, y) - v y) (f' := fun y => uy (x, y) - v' y)
      (by fun_prop) (fun y => (sy x y).sub (hv y)) (by simp [(hbd x hx).1, hv0])
      (by simp [(hbd x hx).2, hv1])
  -- identity 1
  have hI1 : sqNorm u = (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (u (x, y) - v y) ^ 2) +
      ∫ y in (0:ℝ)..1, v y ^ 2 := by
    unfold sqNorm
    have e1 : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, u (x, y) ^ 2 =
        ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, u (x, y) ^ 2 := swap01 (by fun_prop)
    have e2 : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (u (x, y) - v y) ^ 2 =
        ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, (u (x, y) - v y) ^ 2 := swap01 (by fun_prop)
    rw [e1, e2, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (cpy (g := fun x y => (u (x, y) - v y) ^ 2)
        (by fun_prop)) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e3 : ∫ x in (0:ℝ)..1, u (x, y) ^ 2 =
        ∫ x in (0:ℝ)..1, ((u (x, y) - v y) ^ 2 + v y * (2 * u (x, y) - v y)) :=
      intervalIntegral.integral_congr fun x _ => by ring
    have hvy : ∫ x in (0:ℝ)..1, u (x, y) = v y := rfl
    rw [e3, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, hvy,
      intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    ring
  -- identity 2
  have hI2 : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, uy (x, y) ^ 2 =
      (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (uy (x, y) - v' y) ^ 2) +
      ∫ y in (0:ℝ)..1, v' y ^ 2 := by
    have e1 : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, uy (x, y) ^ 2 =
        ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, uy (x, y) ^ 2 := swap01 (by fun_prop)
    have e2 : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (uy (x, y) - v' y) ^ 2 =
        ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, (uy (x, y) - v' y) ^ 2 := swap01 (by fun_prop)
    rw [e1, e2, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (cpy (g := fun x y => (uy (x, y) - v' y) ^ 2)
        (by fun_prop)) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e3 : ∫ x in (0:ℝ)..1, uy (x, y) ^ 2 =
        ∫ x in (0:ℝ)..1, ((uy (x, y) - v' y) ^ 2 + v' y * (2 * uy (x, y) - v' y)) :=
      intervalIntegral.integral_congr fun x _ => by ring
    have hvy : ∫ x in (0:ℝ)..1, uy (x, y) = v' y := rfl
    rw [e3, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, hvy,
      intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    ring
  -- energy split
  have hE : energy u = (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ux (x, y) ^ 2) +
      ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, uy (x, y) ^ 2 := by
    unfold energy
    rw [← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (cpx (g := fun x y => ux (x, y) ^ 2) (by fun_prop)) _ _)
      (Continuous.intervalIntegrable (cpx (g := fun x y => uy (x, y) ^ 2) (by fun_prop)) _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hS1 : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ux (x, y) ^ 2 =
      ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ux (x, y) ^ 2 := swap01 (by fun_prop)
  have hS2 : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (u (x, y) - v y) ^ 2 =
      ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, (u (x, y) - v y) ^ 2 := swap01 (by fun_prop)
  rw [hE, hI1, hI2, hS1]
  rw [← hS2] at hN
  nlinarith [hN, hD, hP]

theorem main_proof :
    IsLeast {C : ℝ | ∀ u : ℝ × ℝ → ℝ, Admissible u → sqNorm u ≤ C * energy u}
        (1 / (2 * Real.pi ^ 2)) ∧
      Admissible extremal ∧
      sqNorm extremal = 1 / (2 * Real.pi ^ 2) * energy extremal := by
  have hp : 0 < π ^ 2 := by positivity
  refine ⟨⟨fun u hu => ?_, fun C hC => ?_⟩, extremal_admissible, ?_⟩
  · have := poincare2D u hu
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have := hC extremal extremal_admissible
    rw [extremal_sqNorm, extremal_energy] at this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [extremal_sqNorm, extremal_energy]
    field_simp
    ring

end OMA.S_mo_357028

theorem OMA.solution : type_of% @OMA.S_mo_357028.main := by
  exact OMA.S_mo_357028.main_proof
