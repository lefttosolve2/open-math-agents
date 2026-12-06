import OMAStatements.S_mo_249832
open OMA.S_mo_249832
open Filter MeasureTheory Set
open scoped BigOperators Topology RealInnerProductSpace
section

variable {d : ℕ} {S : Type*} [MeasurableSpace S]

lemma oma_tangent {L : Parameter d → ℝ} {k : ℝ} {x y : Parameter d}
    {D : Parameter d →L[ℝ] ℝ} (h : StrongConcaveOn univ k L)
    (hd : HasFDerivAt L D x) :
    L y ≤ L x + D (y - x) - k / 2 * ‖y - x‖ ^ 2 := by
  let c := k / 2 * ‖y - x‖ ^ 2
  have hline : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have H : HasDerivAt (fun t : ℝ => L (x + t • (y - x))) (D (y - x)) 0 := by
    have hh : HasFDerivAt L D (x + (0 : ℝ) • (y - x)) := by simpa using hd
    exact hh.comp_hasDerivAt 0 hline
  let g := fun t : ℝ => L (x + t • (y - x)) - L x - t * (L y - L x + c) + t ^ 2 * c
  have hg : HasDerivAt g (D (y - x) - (L y - L x + c)) 0 := by
    convert (((H.sub_const (L x)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (L y - L x + c))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c)) using 1 <;> first | rfl | simp [id]
  have hineq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ g t := by
    intro t ht ht'
    have hh := h.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht') ht
      (sub_add_cancel 1 t)
    have he : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [he] at hh
    rw [norm_sub_rev] at hh
    dsimp [g, c]
    simp only [smul_eq_mul] at hh
    nlinarith
  have hz : 0 ≤ D (y - x) - (L y - L x + c) := by
    have Hs := hg.tendsto_slope.mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => Ne.symm (ne_of_lt ht)))
    apply ge_of_tendsto Hs
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
        with t ht ht'
    have hpos : 0 < t := ht
    have ht1 : t < 1 := ht'
    rw [slope_def_field]
    simp only [sub_zero, show g 0 = 0 by simp [g]]
    exact div_nonneg (hineq t hpos.le ht1.le) hpos.le
  dsimp [c] at hz
  linarith

noncomputable def oma_logSum (f : Parameter d → S → ℝ) {n : ℕ} (xs : Fin n → S) (u : Parameter d) :=
  ∑ i, Real.log (f u (xs i))

lemma oma_sum_strong {f : Parameter d → S → ℝ} {k : ℝ}
    (h : ∀ x, StrongConcaveOn univ k (fun u => Real.log (f u x)))
    {n : ℕ} (xs : Fin n → S) :
    StrongConcaveOn univ ((n : ℝ) * k) (oma_logSum f xs) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => (h (xs i)).2 hx hy ha hb hab)
  simp only [smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hh
  change _ + a * b * (((n : ℝ) * k) / 2 * ‖x - y‖ ^ 2) ≤ _
  unfold oma_logSum
  convert hh using 1 <;> first | rfl | ring

lemma oma_sum_deriv {f : Parameter d → S → ℝ} {score : Parameter d → S → Parameter d}
    (h : ∀ u x, HasGradientAt (fun v => Real.log (f v x)) (score u x) u)
    {n : ℕ} (xs : Fin n → S) (u : Parameter d) :
    HasFDerivAt (oma_logSum f xs)
      (∑ i, InnerProductSpace.toDual ℝ (Parameter d) (score u (xs i))) u := by
  unfold oma_logSum
  exact HasFDerivAt.fun_sum fun i _ => (h u (xs i)).hasFDerivAt

lemma oma_max_exists {L : Parameter d → ℝ} {k : ℝ} (hk : 0 < k)
    (h : StrongConcaveOn univ k L) (hd : Differentiable ℝ L) :
    ∃ z, ∀ y, L y ≤ L z := by
  let D := fderiv ℝ L 0
  let r := 2 * ‖D‖ / k + 1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : Parameter d) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr⟩ hd.continuous.continuousOn
  have hz0 : L 0 ≤ L z := hmax (Metric.mem_closedBall_self hr)
  refine ⟨z, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : Parameter d) r
  · exact hmax hy
  · have hy' : r < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
    have ht := oma_tangent (y := y) h (hd (0 : Parameter d)).hasFDerivAt
    rw [sub_zero] at ht
    change L y ≤ L 0 + D y - k / 2 * ‖y‖ ^ 2 at ht
    have hb := (le_abs_self (D y)).trans (D.le_opNorm y)
    have hh : ‖D‖ ≤ k / 2 * ‖y‖ := by
      dsimp [r] at hy'
      have hq := (div_lt_iff₀ hk).mp (show 2 * ‖D‖ / k < ‖y‖ by linarith)
      nlinarith
    have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg y)
    linarith

lemma oma_gap {L : Parameter d → ℝ} {k : ℝ} (h : StrongConcaveOn univ k L)
    {z y : Parameter d} (hz : ∀ u, L u ≤ L z) :
    k / 4 * ‖z - y‖ ^ 2 ≤ L z - L y := by
  have hmid := h.2 (mem_univ z) (mem_univ y)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at hmid
  have hh := hz ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y)
  linear_combination 2 * (hmid.trans hh)

lemma oma_choose_measurable {X : Type*} [MeasurableSpace X]
    (L : X → Parameter d → ℝ) (k : ℝ) (hk : 0 < k)
    (hc : ∀ x, Continuous (L x)) (hm : ∀ u, Measurable (fun x => L x u))
    (hs : ∀ x, StrongConcaveOn univ k (L x))
    (z : X → Parameter d) (hz : ∀ x u, L x u ≤ L x (z x)) :
    Measurable z := by
  classical
  have hden : ∃ q : ℕ → Parameter d, DenseRange q  := TopologicalSpace.exists_dense_seq _
  obtain ⟨q, hq⟩ := hden
  let e (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹
  have he (m : ℕ) : 0 < e m := by dsimp [e]; positivity
  let good (m j : ℕ) (x : X) := ∀ i, L x (q i) ≤ L x (q j) + e m
  have hgood (m j : ℕ) : MeasurableSet {x | good m j x} := by
    rw [show {x | good m j x} = ⋂ i, {x | L x (q i) ≤ L x (q j) + e m} by
      ext x; simp [good]]
    exact MeasurableSet.iInter (fun i => measurableSet_le (hm _) ((hm _).add_const _))
  have hex (m : ℕ) (x : X) : ∃ j, good m j x := by
    have ho : IsOpen {u | L x (z x) - e m < L x u} := isOpen_lt continuous_const (hc x)
    have hne : ({u | L x (z x) - e m < L x u} : Set (Parameter d)).Nonempty :=
      ⟨z x, sub_lt_self _ (he m)⟩
    obtain ⟨j, hj⟩ := hq.exists_mem_open ho hne
    refine ⟨j, fun i => (hz x (q i)).trans ?_⟩
    exact le_of_lt (by linarith [show L x (z x) - e m < L x (q j) from hj])
  let a (m : ℕ) (x : X) := q (Nat.find (hex m x))
  have ha (m : ℕ) : Measurable (a m) :=
    Measurable.find (f := fun j _ => q j) (fun _ => measurable_const) (hgood m) (hex m)
  have hgap (m : ℕ) (x : X) : k / 4 * ‖z x - a m x‖ ^ 2 ≤ e m := by
    have hg : ∀ i, L x (q i) ≤ L x (a m x) + e m := Nat.find_spec (hex m x)
    have hcl : IsClosed {u | L x u ≤ L x (a m x) + e m} :=
      isClosed_le (hc x) continuous_const
    have hzu : z x ∈ {u | L x u ≤ L x (a m x) + e m} := by
      apply hcl.closure_subset_iff.mpr (Set.range_subset_iff.mpr hg)
      rw [hq.closure_range]
      exact mem_univ _
    exact (oma_gap (hs x) (hz x)).trans (by
      change L x (z x) ≤ L x (a m x) + e m at hzu
      linarith)
  apply measurable_of_tendsto_metrizable ha
  rw [tendsto_pi_nhds]
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (k / 4 * ε ^ 2))
  refine ⟨N, fun m hm' => ?_⟩
  have hh : 0 < k / 4 * ε ^ 2 := by positivity
  have hn : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
  have he' : e m < k / 4 * ε ^ 2 := by
    dsimp [e]
    have hm0 : 0 < (m : ℝ) + 1 := by positivity
    rw [← one_div, div_lt_iff₀ hm0]
    have ht := (div_lt_iff₀ hh).mp (hN.trans_le (show (N : ℝ) ≤ (m : ℝ) + 1 by linarith))
    linarith
  rw [dist_eq_norm, norm_sub_rev]
  by_contra! hbad
  have hsq : ε ^ 2 ≤ ‖z x - a m x‖ ^ 2 := by gcongr
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans (hgap m x))) he'

lemma oma_error_point {f : Parameter d → S → ℝ} {score : Parameter d → S → Parameter d}
    {k : ℝ} (hk : 0 < k)
    (hs : ∀ x, StrongConcaveOn univ k (fun u => Real.log (f u x)))
    (hd : ∀ u x, HasGradientAt (fun v => Real.log (f v x)) (score u x) u)
    {n : ℕ} (hn : 0 < n) (xs : Fin n → S) (θ z : Parameter d)
    (hz : ∀ u, oma_logSum f xs u ≤ oma_logSum f xs z) :
    ‖z - θ‖ ≤ ‖∑ i, score θ (xs i)‖ / ((n : ℝ) * k) := by
  let L := oma_logSum f xs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnκ : 0 < (n : ℝ) * k := mul_pos hn' hk
  have hlocal : IsLocalMax L z := Filter.Eventually.of_forall hz
  have hzero := hlocal.hasFDerivAt_eq_zero (oma_sum_deriv hd xs z)
  have hz' := oma_tangent (y := θ) (oma_sum_strong hs xs) (oma_sum_deriv hd xs z)
  rw [hzero, zero_apply, add_zero, norm_sub_rev] at hz'
  have ht := oma_tangent (y := z) (oma_sum_strong hs xs) (oma_sum_deriv hd xs θ)
  have hi : (∑ i, InnerProductSpace.toDual ℝ (Parameter d) (score θ (xs i))) (z - θ) =
      inner ℝ (∑ i, score θ (xs i)) (z - θ) := by
    rw [← map_sum]
    rfl
  rw [hi] at ht
  have hb := real_inner_le_norm (∑ i, score θ (xs i)) (z - θ)
  rw [le_div_iff₀ hnκ, mul_comm]
  by_cases he : ‖z - θ‖ = 0
  · simp [he]
  · have hp := lt_of_le_of_ne (norm_nonneg (z - θ)) (Ne.symm he)
    apply le_of_mul_le_mul_right _ hp
    nlinarith

end
section

variable {d : ℕ} {S : Type*} [MeasurableSpace S]
variable (P : Measure S) [IsProbabilityMeasure P]

instance oma_sampleProbability (n : ℕ) : IsProbabilityMeasure (sampleLaw P n) := by
  unfold sampleLaw
  infer_instance

lemma oma_eval {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun xs : Fin n → S => xs i) (sampleLaw P n) P :=
  measurePreserving_eval (fun _ : Fin n => P) i

lemma oma_eval_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} (i : Fin n) {g : S → G} (hg : Integrable g P) :
    (∫ xs : Fin n → S, g (xs i) ∂(sampleLaw P n)) = ∫ x, g x ∂P := by
  have h := oma_eval P i
  rw [← h.map_eq] at hg
  simpa only [h.map_eq] using (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm

lemma oma_bounded {f : Parameter d → S → ℝ} (θ : Parameter d)
    (Θ : Set (Parameter d)) (est : Estimator d S)
    (hθ : θ ∈ Θ) (hΘ : Bornology.IsBounded Θ) (hmle : IsMLE Θ f est) :
    (∀ n : ℕ, 0 < n → ∀ p : ℝ, 0 < p →
      Integrable (fun xs => ‖est n xs‖ ^ p) (sampleLaw P n)) ∧
    ((∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      sampleLaw P n {xs | ε ≤ ‖est n xs - θ‖}) atTop (𝓝 0)) →
      Tendsto (meanError P θ est) atTop (𝓝 0)) := by
  obtain ⟨R, hR⟩ := hΘ.subset_closedBall (0 : Parameter d)
  have hnorm (n : ℕ) (hn : 0 < n) (xs : Fin n → S) : ‖est n xs‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ((hmle n hn).2 xs).1
  refine ⟨?_, ?_⟩
  · intro n hn p hp
    have hm : Measurable (fun xs => ‖est n xs‖ ^ p) := ((hmle n hn).1.norm).pow_const _
    refine Integrable.of_bound hm.aestronglyMeasurable (R ^ p) (Filter.Eventually.of_forall fun xs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hnorm n hn xs) hp.le
  · intro hprob
    let B := R + ‖θ‖
    have hb (n : ℕ) (hn : 0 < n) (xs : Fin n → S) : ‖est n xs - θ‖ ≤ B :=
      (norm_sub_le _ _).trans (add_le_add_left (hnorm n hn xs) _)
    have hmean (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
        meanError P θ est n ≤ ε + (sampleLaw P n).real {xs | ε ≤ ‖est n xs - θ‖} * B := by
      let g := fun xs : Fin n → S => ‖est n xs - θ‖
      let A := {xs | ε ≤ g xs}
      have hg : Measurable g := (((hmle n hn).1).sub measurable_const).norm
      have hA : MeasurableSet A := measurableSet_le measurable_const hg
      have hig : Integrable g (sampleLaw P n) := Integrable.of_bound hg.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun xs => by simpa [g] using hb n hn xs)
      have hi₁ : Integrable (fun _ : Fin n → S => ε) (sampleLaw P n) := integrable_const _
      have hi₂ : Integrable (A.indicator (fun _ => B)) (sampleLaw P n) :=
        (integrable_const _).indicator hA
      calc
        meanError P θ est n ≤ ∫ xs, ε + A.indicator (fun _ => B) xs ∂(sampleLaw P n) := by
          refine integral_mono_ae hig (hi₁.add hi₂) (Filter.Eventually.of_forall fun xs => ?_)
          change ‖est n xs - θ‖ ≤ ε + A.indicator (fun _ => B) xs
          by_cases h : xs ∈ A
          · rw [indicator_of_mem h]
            linarith [hb n hn xs]
          · rw [indicator_of_notMem h, add_zero]
            exact le_of_lt (lt_of_not_ge h)
        _ = _ := by
          rw [integral_add hi₁ hi₂, integral_const, integral_indicator_const B hA]
          simp [measureReal_def, A, g, smul_eq_mul]
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Filter.Eventually.of_forall fun n => ha.trans_le (integral_nonneg fun _ => norm_nonneg _)
    · intro a ha
      have hhalf : 0 < a / 2 := by positivity
      have ht := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp (hprob (a / 2) hhalf)
      have hlim : Tendsto (fun n => a / 2 +
          (sampleLaw P n).real {xs | a / 2 ≤ ‖est n xs - θ‖} * B) atTop (𝓝 (a / 2)) := by
        simpa [measureReal_def, Function.comp_def] using
          (tendsto_const_nhds (x := a / 2)).add (ht.mul_const B)
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        (tendsto_order.mp hlim).2 a (by linarith)] with n hn hlt
      exact (hmean n hn (a / 2) hhalf).trans_lt hlt

lemma oma_average_rpow {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ((∑ i, g i) / (n : ℝ)) ^ p ≤ (∑ i, g i ^ p) / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw : (∑ _i : Fin n, ((n : ℝ)⁻¹)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn'.ne']
  have hh := (convexOn_rpow hp).map_sum_le (w := fun _ : Fin n => ((n : ℝ)⁻¹))
    (p := g) (t := Finset.univ) (fun _ _ => inv_nonneg.mpr hn'.le) hw (fun i _ => hg i)
  simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using hh

lemma oma_moment {n : ℕ} (hn : 0 < n) (θ : Parameter d) (z : (Fin n → S) → Parameter d)
    (hz : Measurable z) (s : S → Parameter d) {k : ℝ} (hk : 0 < k)
    (hpoint : ∀ xs, ‖z xs - θ‖ ≤ ‖∑ i, s (xs i)‖ / ((n : ℝ) * k))
    {p : ℝ} (hp : 1 ≤ p) (hi : Integrable (fun x => ‖s x‖ ^ p) P) :
    Integrable (fun xs => ‖z xs‖ ^ p) (sampleLaw P n) ∧
    (∫ xs, ‖z xs - θ‖ ^ p ∂(sampleLaw P n)) ≤ (∫ x, ‖s x‖ ^ p ∂P) / k ^ p := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp0 : 0 ≤ p := by linarith
  let G := fun xs : Fin n → S => (∑ i, ‖s (xs i)‖ ^ p) / (n : ℝ) / k ^ p
  have hGint : Integrable G (sampleLaw P n) := by
    have hh : Integrable (fun xs : Fin n → S => ∑ i, ‖s (xs i)‖ ^ p) (sampleLaw P n) := by
      apply integrable_finsetSum
      intro i _
      exact (oma_eval P i).integrable_comp_of_integrable hi
    simpa only [G, div_eq_mul_inv] using (hh.mul_const ((n : ℝ)⁻¹)).mul_const ((k ^ p)⁻¹)
  have hpt (xs : Fin n → S) : ‖z xs - θ‖ ^ p ≤ G xs := by
    have ht := (hpoint xs).trans
      ((div_le_div_iff_of_pos_right (mul_pos hn' hk)).mpr (norm_sum_le _ _))
    have ht' := Real.rpow_le_rpow (norm_nonneg _) ht hp0
    rw [← div_div, Real.div_rpow (by positivity) hk.le] at ht'
    exact ht'.trans (div_le_div_of_nonneg_right
      (oma_average_rpow hn hp (fun i => ‖s (xs i)‖) (fun _ => norm_nonneg _))
      (Real.rpow_nonneg hk.le _))
  have hzm : Measurable (fun xs => ‖z xs - θ‖ ^ p) :=
    ((hz.sub measurable_const).norm).pow_const _
  have hzi : Integrable (fun xs => ‖z xs - θ‖ ^ p) (sampleLaw P n) :=
    hGint.mono' hzm.aestronglyMeasurable (Filter.Eventually.of_forall fun xs => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hpt xs)
  refine ⟨?_, (integral_mono_ae hzi hGint (Filter.Eventually.of_forall hpt)).trans_eq ?_⟩
  · have hh : Integrable (fun xs => 2 ^ p * (‖z xs - θ‖ ^ p + ‖θ‖ ^ p)) (sampleLaw P n) :=
      (hzi.add (integrable_const _)).const_mul _
    refine hh.mono' (hz.norm.pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun xs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have ht : ‖z xs‖ ≤ ‖z xs - θ‖ + ‖θ‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z xs - θ) θ
    have hpow (x : ℝ) (hx : 0 ≤ x) : (2 * x) ^ p = 2 ^ p * x ^ p :=
      Real.mul_rpow (by norm_num) hx
    rcases le_total ‖z xs - θ‖ ‖θ‖ with h | h
    · calc
        _ ≤ (2 * ‖θ‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) (by linarith) hp0
        _ ≤ _ := by
          rw [hpow _ (norm_nonneg _)]
          gcongr
          exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg (z xs - θ)) p)
    · calc
        _ ≤ (2 * ‖z xs - θ‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) (by linarith) hp0
        _ ≤ _ := by
          rw [hpow _ (norm_nonneg _)]
          gcongr
          exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg θ) p)
  · dsimp [G]
    simp only [div_eq_mul_inv, integral_mul_const]
    have hI (i : Fin n) : Integrable (fun xs : Fin n → S => ‖s (xs i)‖ ^ p) (sampleLaw P n) :=
      (oma_eval P i).integrable_comp_of_integrable hi
    rw [integral_finsetSum Finset.univ (fun i _ => hI i)]
    simp_rw [oma_eval_integral P _ hi]
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_left_comm, hn'.ne']

end
section

variable {d : ℕ} {S : Type*} [MeasurableSpace S]
variable (P : Measure S) [IsProbabilityMeasure P]

lemma oma_variance {n : ℕ} (s : S → Parameter d) (hs : Measurable s)
    (hi : Integrable (fun x => ‖s x‖ ^ (2 : ℕ)) P) (hzero : (∫ x, s x ∂P) = 0) :
    Integrable (fun xs : Fin n → S => ‖∑ i, s (xs i)‖ ^ (2 : ℕ)) (sampleLaw P n) ∧
    (∫ xs : Fin n → S, ‖∑ i, s (xs i)‖ ^ (2 : ℕ) ∂(sampleLaw P n)) =
      (n : ℝ) * (∫ x, ‖s x‖ ^ (2 : ℕ) ∂P) := by
  classical
  let X (i : Fin n) (xs : Fin n → S) := s (xs i)
  let μ := sampleLaw P n
  let Q := ∫ x, ‖s x‖ ^ (2 : ℕ) ∂P
  have hsI : Integrable s P :=
    (hi.add (integrable_const (1 : ℝ))).mono' hs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        change ‖s x‖ ≤ ‖s x‖ ^ 2 + 1
        nlinarith [sq_nonneg (‖s x‖ - 1)])
  have hXi (i : Fin n) : Integrable (X i) μ := (oma_eval P i).integrable_comp_of_integrable hsI
  have hX2 (i : Fin n) : Integrable (fun xs => ‖X i xs‖ ^ (2 : ℕ)) μ :=
    (oma_eval P i).integrable_comp_of_integrable hi
  have hInd : ProbabilityTheory.iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ => s)
      (fun _ => hs.aemeasurable)
  have hprod (i j : Fin n) : Integrable (fun xs => inner ℝ (X i xs) (X j xs)) μ := by
    have hm : Measurable (fun xs => inner ℝ (X i xs) (X j xs)) :=
      (hs.comp (oma_eval P i).measurable).inner (hs.comp (oma_eval P j).measurable)
    refine (((hX2 i).add (hX2 j)).mul_const (1 / 2 : ℝ)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun xs => ?_)
    change ‖inner ℝ (X i xs) (X j xs)‖ ≤ (‖X i xs‖ ^ 2 + ‖X j xs‖ ^ 2) * (1 / 2)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖X i xs‖ - ‖X j xs‖)])
  have hkey (i j : Fin n) : (∫ xs, inner ℝ (X i xs) (X j xs) ∂μ) = if i = j then Q else 0 := by
    split_ifs with h
    · subst j
      simp only [real_inner_self_eq_norm_sq]
      exact oma_eval_integral P i hi
    · let B : Parameter d →L[ℝ] Parameter d →L[ℝ] ℝ := innerSL ℝ
      have hh := (hInd.indepFun h).integral_bilin (hXi i) (hXi j) B
      change (∫ xs, inner ℝ (X i xs) (X j xs) ∂μ) =
        inner ℝ (∫ xs, X i xs ∂μ) (∫ xs, X j xs ∂μ) at hh
      rw [hh]
      change inner ℝ (∫ xs, s (xs i) ∂(sampleLaw P n)) (∫ xs, s (xs j) ∂(sampleLaw P n)) = 0
      rw [oma_eval_integral P i hsI, hzero]
      simp
  have hsum (xs : Fin n → S) : ‖∑ i, X i xs‖ ^ (2 : ℕ) =
      ∑ i, ∑ j, inner ℝ (X i xs) (X j xs) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  have Isum (i : Fin n) : Integrable (fun xs => ∑ j, inner ℝ (X i xs) (X j xs)) μ :=
    integrable_finsetSum _ (fun j _ => hprod i j)
  change Integrable (fun xs => ‖∑ i, X i xs‖ ^ (2 : ℕ)) μ ∧
    (∫ xs, ‖∑ i, X i xs‖ ^ (2 : ℕ) ∂μ) = (n : ℝ) * Q
  simp_rw [hsum]
  refine ⟨integrable_finsetSum _ (fun i _ => Isum i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => Isum i)]
  simp_rw [integral_finsetSum _ (fun j _ => hprod _ j), hkey]
  simp [Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]

lemma oma_rate {n : ℕ} (hn : 0 < n) (θ : Parameter d) (z : (Fin n → S) → Parameter d)
    (hz : Measurable z) (s : S → Parameter d) (hs : Measurable s) {k : ℝ} (hk : 0 < k)
    (hpoint : ∀ xs, ‖z xs - θ‖ ≤ ‖∑ i, s (xs i)‖ / ((n : ℝ) * k))
    (hi : Integrable (fun x => ‖s x‖ ^ (2 : ℕ)) P) (hzero : (∫ x, s x ∂P) = 0) :
    (∫ xs, ‖z xs - θ‖ ∂(sampleLaw P n)) ≤
      Real.sqrt ((∫ x, ‖s x‖ ^ (2 : ℕ) ∂P) / n) / k := by
  let μ := sampleLaw P n
  letI : IsProbabilityMeasure μ := oma_sampleProbability P n
  let g := fun xs : Fin n → S => ‖z xs - θ‖
  let Q := ∫ x, ‖s x‖ ^ (2 : ℕ) ∂P
  let c := (n : ℝ) * k
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < c := mul_pos hn' hk
  have hQ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hm : Measurable g := (hz.sub measurable_const).norm
  obtain ⟨hI, heq⟩ := oma_variance P s hs hi hzero (n := n)
  have hIb : Integrable (fun xs : Fin n → S => ‖∑ i, s (xs i)‖ ^ 2 / c ^ 2) μ := by
    simpa only [div_eq_mul_inv] using hI.mul_const ((c ^ 2)⁻¹)
  have hpt (xs : Fin n → S) : g xs ^ 2 ≤ ‖∑ i, s (xs i)‖ ^ 2 / c ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint xs) _
  have hG2 : Integrable (fun xs => g xs ^ (2 : ℕ)) μ :=
    hIb.mono' (hm.pow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun xs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g xs))]
      exact hpt xs)
  have hG : Integrable g μ := (hG2.add (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun xs => by
      change ‖g xs‖ ≤ g xs ^ 2 + 1
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      nlinarith [sq_nonneg (g xs - 1)])
  have hj : (∫ xs, g xs ∂μ) ^ (2 : ℕ) ≤ ∫ xs, g xs ^ (2 : ℕ) ∂μ := by
    have hcv : ConvexOn ℝ (Ici 0) (fun x : ℝ => x ^ (2 : ℕ)) := by
      simpa only [← Real.rpow_natCast] using (convexOn_rpow (p := (2 : ℕ)) (by norm_num))
    exact hcv.map_integral_le (by fun_prop) isClosed_Ici
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hG hG2
  have hbound : (∫ xs, g xs ∂μ) ^ (2 : ℕ) ≤ (n : ℝ) * Q / c ^ 2 := by
    refine hj.trans ((integral_mono_ae hG2 hIb (Filter.Eventually.of_forall hpt)).trans_eq ?_)
    change (∫ xs : Fin n → S, ‖∑ i, s (xs i)‖ ^ (2 : ℕ) / c ^ 2 ∂(sampleLaw P n)) = _
    simp only [div_eq_mul_inv, integral_mul_const, heq, Q]
  have hh : (n : ℝ) * Q / c ^ 2 = (Real.sqrt (Q / n) / k) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (div_nonneg hQ hn'.le)]
    dsimp [c]
    field_simp
  rw [hh] at hbound
  change (∫ xs, g xs ∂μ) ≤ Real.sqrt (Q / n) / k
  have hnonneg : 0 ≤ Real.sqrt (Q / n) / k := by positivity
  exact (sq_le_sq₀ (integral_nonneg fun _ => norm_nonneg _) hnonneg).mp hbound

end

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_249832.main := by
  classical
  intro d S _ base f θ hpos hf hP
  let P := modelLaw base f θ
  letI : IsProbabilityMeasure P := hP θ
  change _ ∧ _
  refine ⟨oma_bounded P θ, ?_⟩
  intro k score hk hs hd hm
  have hdiff (n : ℕ) (xs : Fin n → S) : Differentiable ℝ (oma_logSum f xs) :=
    fun u => (oma_sum_deriv hd xs u).differentiableAt
  have hmax (n : ℕ) (xs : Fin n → S) : ∃ z, ∀ u, oma_logSum f xs u ≤ oma_logSum f xs z := by
    by_cases hn : 0 < n
    · exact oma_max_exists (mul_pos (by exact_mod_cast hn) hk) (oma_sum_strong hs xs) (hdiff n xs)
    · have h : n = 0 := by omega
      subst n
      exact ⟨0, by simp [oma_logSum]⟩
  let est : Estimator d S := fun n xs => Classical.choose (hmax n xs)
  have hest (n : ℕ) (xs : Fin n → S) (u : Parameter d) :
      oma_logSum f xs u ≤ oma_logSum f xs (est n xs) :=
    Classical.choose_spec (hmax n xs) u
  constructor
  · refine ⟨est, fun n hn => ⟨?_, fun xs => ⟨mem_univ _, fun u _ => hest n xs u⟩⟩⟩
    refine oma_choose_measurable (oma_logSum f) ((n : ℝ) * k)
      (mul_pos (by exact_mod_cast hn) hk) (fun xs => (hdiff n xs).continuous) ?_
      (oma_sum_strong hs) (est n) (hest n)
    intro u
    unfold oma_logSum
    exact Finset.measurable_sum _ fun i _ => (hf u).log.comp (measurable_pi_apply i)
  · intro z hz
    have hpoint (n : ℕ) (hn : 0 < n) (xs : Fin n → S) :
        ‖z n xs - θ‖ ≤ ‖∑ i, score θ (xs i)‖ / ((n : ℝ) * k) :=
      oma_error_point hk hs hd hn xs θ (z n xs) (fun u => ((hz n hn).2 xs).2 u (mem_univ _))
    constructor
    · intro p hp hi n hn
      exact oma_moment P hn θ (z n) (hz n hn).1 (score θ) hk (hpoint n hn) hp hi
    · intro hi hzero
      have hr (n : ℕ) (hn : 0 < n) := oma_rate P hn θ (z n) (hz n hn).1 (score θ) hm hk
        (hpoint n hn) hi hzero
      refine ⟨hr, ?_⟩
      let Q := ∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P
      have hN : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have ht : Tendsto (fun n : ℕ => Real.sqrt (Q / n) / k) atTop (𝓝 0) := by
        have hq : Tendsto (fun n : ℕ => Q / n) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using hN.const_mul Q
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hq).div_const k
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Filter.Eventually.of_forall fun n => integral_nonneg fun _ => norm_nonneg _)
        ((eventually_gt_atTop (0 : ℕ)).mono fun n hn => hr n hn)
