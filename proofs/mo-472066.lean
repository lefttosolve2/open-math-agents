import OMAStatements.S_mo_472066

-- Credit: @deepqntm

/-!
The conformal coefficients are
  exp((1 + cos((n + 1) x₀)) / (n + 1)²) / (1 - ‖x‖²)².
Their lengths dominate those of the Poincaré metric scaled by a constant.
The logarithmic barrier controls approach to the boundary, and the curvature
bounds hold on the entire disk. The coefficients converge pointwise, but
the second derivative in the first coordinate direction at the origin has
limit 3, whereas the pointwise limit has second derivative 4 there.
-/

open Set Filter MeasureTheory InnerProductSpace OMA.S_mo_472066
open scoped ContDiff Interval Topology RealInnerProductSpace

private noncomputable def gap (x : Plane) : ℝ := 1 - ‖x‖ ^ 2

private theorem gap_pos {x : Plane} (hx : x ∈ disk) : 0 < gap x := by
  have hn : ‖x‖ < 1 := by simpa [disk, Metric.mem_ball] using hx
  unfold gap
  nlinarith [norm_nonneg x]

private theorem gap_le_one (x : Plane) : gap x ≤ 1 := by
  unfold gap
  nlinarith

private theorem smooth_gap {k : ℕ∞ω} : ContDiff ℝ k gap := by
  exact contDiff_const.sub (contDiff_norm_sq ℝ)

private noncomputable def radialLog (x : Plane) : ℝ := -2 * Real.log (gap x)

private theorem smooth_radialLog {k : ℕ∞ω} : ContDiffOn ℝ k radialLog disk :=
  contDiffOn_const.mul (smooth_gap.contDiffOn.log fun _ hx => (gap_pos hx).ne')

private theorem disk_open : IsOpen disk := Metric.isOpen_ball

/-- Twice differentiating the restriction to a line evaluates the Hessian on the direction twice. -/
private theorem secondAlong {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f disk)
    {x : Plane} (hx : x ∈ disk) (e : Plane) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • e)) 0 =
      iteratedFDerivWithin ℝ 2 f disk x ![e, e] := by
  let L : ℝ →L[ℝ] Plane := ContinuousLinearMap.toSpanSingleton ℝ e
  let S : Set Plane := (fun z : Plane => x + z) ⁻¹' disk
  have hS : IsOpen S := disk_open.preimage (by fun_prop)
  have hc : ContDiffOn ℝ 2 (fun z : Plane => f (x + z)) S :=
    hf.comp (by fun_prop) (fun _ hz => hz)
  have hxL : L 0 ∈ S := by simpa [S, L] using hx
  have h := L.iteratedFDerivWithin_comp_right hc hS.uniqueDiffOn
    (hS.preimage L.continuous).uniqueDiffOn hxL (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 (hS.preimage L.continuous) hxL,
    iteratedFDerivWithin_of_isOpen 2 hS hxL] at h
  have hh := DFunLike.congr_fun h (fun _ : Fin 2 => (1 : ℝ))
  rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDerivWithin_of_isOpen 2 disk_open hx]
  have hvec : (fun _ : Fin 2 => e) = ![e, e] := by
    funext j
    fin_cases j <;> rfl
  simpa [Function.comp_def, L, iteratedFDeriv_comp_add_left, hvec] using hh

private noncomputable def axis : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun _ _

private theorem axis_inner (x : Plane) (i : Fin 2) : ⟪x, axis i⟫ = x i := by
  rw [real_inner_comm]
  exact EuclideanSpace.basisFun_inner (Fin 2) ℝ x i

private theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 :=
  axis.orthonormal.norm_eq_one i

private theorem axis_coord (i j : Fin 2) : axis i j = if i = j then 1 else 0 := by
  rw [← axis_inner]
  exact axis.inner_eq_ite i j

private theorem gapAlong (x : Plane) (i : Fin 2) (t : ℝ) :
    gap (x + t • axis i) = gap x - 2 * x i * t - t ^ 2 := by
  unfold gap
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, axis_norm, mul_one, sq_abs, real_inner_smul_right,
    axis_inner]
  ring

private theorem deriv_gapAlong (x : Plane) (i : Fin 2) (t : ℝ) :
    deriv (fun s : ℝ => gap (x + s • axis i)) t = -2 * x i - 2 * t := by
  have h : (fun s : ℝ => gap (x + s • axis i)) =
      fun s => gap x - (2 * x i) * s - s ^ 2 := funext (gapAlong x i)
  rw [h]
  have hD := (((hasDerivAt_id t).const_mul (2 * x i)).const_sub (gap x)).sub
    ((hasDerivAt_id t).pow 2)
  exact hD.deriv.trans (by simp)

private theorem second_gapAlong (x : Plane) (i : Fin 2) :
    iteratedDeriv 2 (fun t : ℝ => gap (x + t • axis i)) 0 = -2 := by
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [show deriv (fun s : ℝ => gap (x + s • axis i)) =
    fun t => -2 * x i - 2 * t from funext (deriv_gapAlong x i)]
  convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub (-2 * x i)).deriv using 1 <;> norm_num

private theorem second_log {y : ℝ} (hy : y ≠ 0) : iteratedDeriv 2 Real.log y = -(y⁻¹)^2 := by
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, Real.deriv_log']
  change deriv (fun z : ℝ => z⁻¹) y = -(y⁻¹)^2
  calc
    _ = -1 / y ^ 2 := ((hasDerivAt_id y).inv hy).deriv
    _ = _ := by simp [div_eq_mul_inv, inv_pow]

set_option maxHeartbeats 600000 in
private theorem radialAlong_second {x : Plane} (hx : x ∈ disk) (i : Fin 2) :
    iteratedDeriv 2 (fun t : ℝ => radialLog (x + t • axis i)) 0 =
      4 / gap x + 8 * (x i)^2 / (gap x)^2 := by
  let f := fun t : ℝ => gap (x + t • axis i)
  have hf : ContDiff ℝ 2 f := smooth_gap.comp (by fun_prop)
  have hf0 : f 0 = gap x := by simp [f]
  have hlog : ContDiffAt ℝ 2 Real.log (f 0) :=
    Real.contDiffAt_log.mpr (by rw [hf0]; exact (gap_pos hx).ne')
  calc
    _ = (-2 : ℝ) * iteratedDeriv 2 (Real.log ∘ f) 0 :=
      iteratedDeriv_const_mul (-2) (hlog.comp 0 hf.contDiffAt)
    _ = _ := by
      rw [iteratedDeriv_comp_two hlog hf.contDiffAt, second_log (by rw [hf0]; exact (gap_pos hx).ne'),
        Real.deriv_log, hf0, deriv_gapAlong, second_gapAlong]
      field_simp [(gap_pos hx).ne']
      ring

private noncomputable def pathSpeed (q : Plane → ℝ) (γ : ℝ → Plane) (t : ℝ) : ℝ :=
  Real.sqrt (q (γ t)) * ‖derivWithin γ (Icc 0 1) t‖

private def lengths (q : Plane → ℝ) (x y : Plane) : Set ℝ :=
  {l | ∃ γ : ℝ → Plane, ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) disk ∧
    γ 0 = x ∧ γ 1 = y ∧ l = ∫ t in (0 : ℝ)..1, pathSpeed q γ t}

private theorem speed_integrable {q : Plane → ℝ} (hq : ContinuousOn q disk) {γ : ℝ → Plane}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hmap : MapsTo γ (Icc 0 1) disk) :
    IntervalIntegrable (pathSpeed q γ) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  exact (Real.continuous_sqrt.comp_continuousOn (hq.comp hγ.continuousOn hmap)).mul
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl).norm

private theorem segment_maps {s : Set Plane} (hs : Convex ℝ s) {x y : Plane} (hx : x ∈ s)
    (hy : y ∈ s) : MapsTo (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) s := by
  intro t ht
  rw [AffineMap.lineMap_apply_module]
  exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

private theorem line_smooth (x y : Plane) :
    ContDiffOn ℝ 1 (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) := by
  have h : (AffineMap.lineMap x y : ℝ → Plane) = fun t => t • (y - x) + x :=
    funext (AffineMap.lineMap_apply_module' x y)
  rw [h]
  fun_prop

private theorem lengths_nonempty (q : Plane → ℝ) {x y : Plane} (hx : x ∈ disk)
    (hy : y ∈ disk) : (lengths q x y).Nonempty :=
  ⟨_, AffineMap.lineMap x y, line_smooth x y, segment_maps (convex_ball _ _) hx hy,
    AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _, rfl⟩

private theorem lengths_bounded (q : Plane → ℝ) (x y : Plane) : BddBelow (lengths q x y) := by
  refine ⟨0, ?_⟩
  rintro l ⟨γ, _, _, _, _, rfl⟩
  exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => by unfold pathSpeed; positivity

private theorem length_upper {q : Plane → ℝ} (hq : ContinuousOn q disk) {R C : ℝ}
    (hR : R < 1) (hC : ∀ z ∈ Metric.closedBall (0 : Plane) R, Real.sqrt (q z) ≤ C)
    {x y : Plane} (hx : x ∈ Metric.closedBall 0 R) (hy : y ∈ Metric.closedBall 0 R) :
    lengthDistance q x y ≤ C * dist x y := by
  let γ : ℝ → Plane := AffineMap.lineMap x y
  have hγ := line_smooth x y
  have hseg := segment_maps (convex_closedBall (0 : Plane) R) hx hy
  have hmap : MapsTo γ (Icc 0 1) disk :=
    fun _ ht => (Metric.closedBall_subset_ball hR) (hseg ht)
  let L : ℝ := ∫ t in (0 : ℝ)..1, pathSpeed q γ t
  have hL : L ∈ lengths q x y := ⟨γ, hγ, hmap,
    AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _, rfl⟩
  refine (csInf_le (lengths_bounded q x y) hL).trans ?_
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : derivWithin γ (Icc 0 1) t = y - x := by
    have H := ((hasDerivAt_id t).smul_const (y - x)).add_const x
    have He : HasDerivAt γ (y - x) t := by
      rw [show γ = fun s => s • (y - x) + x from
        funext (AffineMap.lineMap_apply_module' x y)]
      simpa only [id_eq, one_smul] using H
    exact He.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc (by norm_num)) t ht)
  have hle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : pathSpeed q γ t ≤ C * dist x y := by
    rw [pathSpeed, hd t ht, ← dist_eq_norm_sub, dist_comm y x]
    exact mul_le_mul_of_nonneg_right (hC _ (hseg ht)) dist_nonneg
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (speed_integrable hq hγ hmap) (intervalIntegrable_const (c := C * dist x y)) hle
  simpa [L] using hi

private noncomputable def barrier (x : Plane) : ℝ := -Real.log (gap x)

private theorem norm_lt_one {x : Plane} (hx : x ∈ disk) : ‖x‖ < 1 := by
  simpa [disk, Metric.mem_ball] using hx

private theorem length_lower {q : Plane → ℝ} (hq : ContinuousOn q disk)
    (hlo : ∀ z ∈ disk, (gap z)⁻¹ ≤ Real.sqrt (q z))
    {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    dist x y ≤ lengthDistance q x y ∧ |barrier y - barrier x| ≤ 2 * lengthDistance q x y := by
  have hne := lengths_nonempty q hx hy
  have bounds : ∀ l ∈ lengths q x y, dist x y ≤ l ∧ |barrier y - barrier x| ≤ 2 * l := by
    rintro l ⟨γ, hγ, hmap, rfl, rfl, rfl⟩
    have hgdiff : DifferentiableOn ℝ γ (Ioo (0 : ℝ) 1) :=
      (hγ.differentiableOn (by norm_num)).mono Ioo_subset_Icc_self
    have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt γ (derivWithin γ (Icc 0 1) t) t := by
      have hh := (hγ.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
      exact hh.hasDerivAt (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
    have hdz (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : deriv γ t = derivWithin γ (Icc 0 1) t :=
      (hd t ht).deriv
    have hi := speed_integrable hq hγ hmap
    constructor
    · have hle : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → ‖deriv γ t‖ ≤ pathSpeed q γ t :=
        ae_of_all _ fun t ht => by
          have hg := gap_pos (hmap (Ioo_subset_Icc_self ht))
          have h1 : 1 ≤ (gap (γ t))⁻¹ := (one_le_inv₀ hg).mpr (gap_le_one _)
          rw [hdz t ht, pathSpeed]
          simpa using mul_le_mul_of_nonneg_right (h1.trans (hlo _ (hmap (Ioo_subset_Icc_self ht))))
            (norm_nonneg (derivWithin γ (Icc 0 1) t))
      simpa [← dist_eq_norm_sub, dist_comm] using
        norm_sub_le_integral_of_norm_deriv_le_of_le (by norm_num) hγ.continuousOn hgdiff hle hi
    · have hbcont : ContinuousOn barrier disk := by
        exact (show ContDiffOn ℝ 0 (fun z => Real.log (gap z)) disk from
          smooth_gap.contDiffOn.log (fun _ hz => (gap_pos hz).ne')).continuousOn.neg
      have hb (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          HasDerivAt (fun s => barrier (γ s))
            (2 * ⟪γ t, derivWithin γ (Icc 0 1) t⟫ / gap (γ t)) t := by
        have hg := (hasDerivAt_const t (1 : ℝ)).sub (hd t ht).norm_sq
        have H := (hg.log (gap_pos (hmap (Ioo_subset_Icc_self ht))).ne').neg
        convert! H using 1
        simp [gap, neg_div]
      have hB (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          ‖deriv (fun s => barrier (γ s)) t‖ ≤ 2 * pathSpeed q γ t := by
        let z := γ t
        let v := derivWithin γ (Icc 0 1) t
        have hz : z ∈ disk := hmap (Ioo_subset_Icc_self ht)
        have hprod : |⟪z, v⟫| ≤ ‖v‖ :=
          (abs_real_inner_le_norm z v).trans (by
            simpa using mul_le_mul_of_nonneg_right (norm_lt_one hz).le (norm_nonneg v))
        rw [(hb t ht).deriv, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (gap_pos hz)]
        norm_num only [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        change 2 * |⟪z, v⟫| / gap z ≤ 2 * (Real.sqrt (q z) * ‖v‖)
        rw [mul_div_assoc, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hlo z hz) hprod (abs_nonneg _)
          (Real.sqrt_nonneg _)) (by norm_num)
      have hdB : DifferentiableOn ℝ (fun t => barrier (γ t)) (Ioo 0 1) :=
        fun t ht => (hb t ht).differentiableAt.differentiableWithinAt
      have hle : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 →
          ‖deriv (fun s => barrier (γ s)) t‖ ≤ 2 * pathSpeed q γ t :=
        ae_of_all _ hB
      have H := norm_sub_le_integral_of_norm_deriv_le_of_le (by norm_num)
        (hbcont.comp hγ.continuousOn hmap) hdB hle (hi.const_mul 2)
      simpa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] using H
  refine ⟨le_csInf hne fun l hl => (bounds l hl).1, ?_⟩
  have h := le_csInf hne (fun l hl => (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (by simpa [mul_comm] using (bounds l hl).2))
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h |>.trans_eq (mul_comm ..)

private theorem complete_of_growth {q : Plane → ℝ} (hq : ContinuousOn q disk)
    (hlo : ∀ z ∈ disk, (gap z)⁻¹ ≤ Real.sqrt (q z))
    (u : ℕ → Plane) (hu : ∀ i, u i ∈ disk)
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, lengthDistance q (u i) (u j) < ε) :
    ∃ x ∈ disk, Tendsto (fun i => lengthDistance q (u i) x) atTop (nhds 0) := by
  have hCu : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun i hi j hj => (length_lower hq hlo (hu i) (hu j)).1.trans_lt (hN i hi j hj)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCu
  obtain ⟨N, hN⟩ := hC 1 zero_lt_one
  let B := barrier (u N) + 2
  have he : ∀ᶠ n in atTop, Real.exp (-B) ≤ gap (u n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd := (length_lower hq hlo (hu N) (hu n)).2
    have hBn := le_abs_self (barrier (u n) - barrier (u N))
    have hlog : -B ≤ Real.log (gap (u n)) := by
      have hh := hN N le_rfl n hn
      dsimp [B] at *
      unfold barrier at *
      linarith
    simpa [Real.exp_log (gap_pos (hu n))] using Real.exp_le_exp.mpr hlog
  have hgap := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((smooth_gap (k := 0)).continuous.continuousAt.tendsto.comp hx) he
  have hxd : x ∈ disk := by
    have hp := (Real.exp_pos (-B)).trans_le hgap
    rw [disk, Metric.mem_ball, dist_zero_right]
    unfold gap at hp
    nlinarith [norm_nonneg x]
  obtain ⟨R, hxR, hR⟩ := exists_between (norm_lt_one hxd)
  have hRd : Metric.closedBall (0 : Plane) R ⊆ disk := Metric.closedBall_subset_ball hR
  have hxb : x ∈ Metric.closedBall (0 : Plane) R := by
    simpa [Metric.mem_closedBall] using hxR.le
  let S := Metric.closedBall (0 : Plane) R
  obtain ⟨C, hC⟩ : BddAbove ((fun z => Real.sqrt (q z)) '' S) :=
    (isCompact_closedBall _ _).bddAbove_image
      (Real.continuous_sqrt.comp_continuousOn (hq.mono hRd))
  have heu : ∀ᶠ n in atTop, u n ∈ S := by
    filter_upwards [(continuous_norm.continuousAt.tendsto.comp hx).eventually_lt_const hxR] with n hn
    simpa [S, Metric.mem_closedBall] using hn.le
  refine ⟨x, hxd, ?_⟩
  have hup : ∀ᶠ n in atTop, lengthDistance q (u n) x ≤ C * dist (u n) x := by
    filter_upwards [heu] with n hn
    exact length_upper hq hR (fun z hz => hC (mem_image_of_mem _ hz)) hn hxb
  have hlo' : ∀ᶠ n in atTop, 0 ≤ lengthDistance q (u n) x :=
    .of_forall fun n => dist_nonneg.trans (length_lower hq hlo (hu n) hxd).1
  have ht := ((continuous_id : Continuous (id : Plane → Plane)).dist
    (continuous_const : Continuous (fun _ : Plane => x))).continuousAt.tendsto.comp hx
  have hdist : Tendsto (fun n => dist (u n) x) atTop (nhds 0) := by simpa [Function.comp_def] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := C)).mul hdist) hlo' hup

private noncomputable def cosinePerturbation (a : ℝ) (x : Plane) : ℝ :=
  (a⁻¹)^2 * (1 + Real.cos (a * x 0))

private theorem smooth_oscillation (a : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (cosinePerturbation a) := by
  change ContDiff ℝ k (fun x => (a⁻¹)^2 * (1 + Real.cos (a * EuclideanSpace.proj 0 x)))
  fun_prop

private theorem osc_nonneg (a : ℝ) (x : Plane) : 0 ≤ cosinePerturbation a x := by
  exact mul_nonneg (sq_nonneg _) (by linarith [Real.neg_one_le_cos (a * x 0)])

private theorem osc_le (a : ℝ) (x : Plane) : cosinePerturbation a x ≤ 2 * (a⁻¹)^2 := by
  unfold cosinePerturbation
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.cos_le_one (a * x 0)]) (sq_nonneg _)

private theorem deriv_oscAlong (a : ℝ) (x : Plane) (i : Fin 2) (t : ℝ) :
    deriv (fun s : ℝ => cosinePerturbation a (x + s • axis i)) t =
      (a⁻¹)^2 * (-(Real.sin (a * (x 0 + t * axis i 0))) * (a * axis i 0)) := by
  have H := ((hasDerivAt_const t (x 0)).add ((hasDerivAt_id t).mul_const (axis i 0))).const_mul a
  have H' := ((H.cos.const_add 1).const_mul ((a⁻¹)^2)).deriv
  simpa [cosinePerturbation, id_def] using H'

set_option maxHeartbeats 600000 in
private theorem oscAlong_second {a : ℝ} (ha : a ≠ 0) (x : Plane) (i : Fin 2) :
    iteratedDeriv 2 (fun t : ℝ => cosinePerturbation a (x + t • axis i)) 0 =
      if i = 0 then -Real.cos (a * x 0) else 0 := by
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, funext (deriv_oscAlong a x i)]
  have H := ((hasDerivAt_const (0 : ℝ) (x 0)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (axis i 0))).const_mul a
  have He := (((H.sin.neg).mul_const (a * axis i 0)).const_mul ((a⁻¹)^2)).deriv
  rw [show deriv (fun s : ℝ => (a⁻¹)^2 *
      (-(Real.sin (a * (x 0 + s * axis i 0))) * (a * axis i 0))) 0 = _ from He]
  by_cases hi : i = 0
  · subst i
    simp [axis_coord]
    field_simp
  · simp [axis_coord, hi]

private theorem laplacian_radial {x : Plane} (hx : x ∈ disk) :
    laplacianWithin radialLog disk x = 8 / (gap x)^2 := by
  have hnorm : (x 0)^2 + (x 1)^2 = ‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis radialLog disk_open.uniqueDiffOn hx axis]
  simp_rw [← secondAlong smooth_radialLog hx, radialAlong_second hx]
  rw [Fin.sum_univ_two]
  calc
    _ = (8 * gap x + 8 * ((x 0)^2 + (x 1)^2)) / (gap x)^2 := by
      field_simp [(gap_pos hx).ne']
      ring
    _ = _ := by rw [hnorm]; unfold gap; ring

private theorem laplacian_osc {a : ℝ} (ha : a ≠ 0) {x : Plane} (hx : x ∈ disk) :
    laplacianWithin (cosinePerturbation a) disk x = -Real.cos (a * x 0) := by
  rw [laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis (cosinePerturbation a)
    disk_open.uniqueDiffOn hx axis]
  simp_rw [← secondAlong (smooth_oscillation a).contDiffOn hx, oscAlong_second ha]
  simp

private noncomputable def coefficient (a : ℝ) (x : Plane) : ℝ :=
  Real.exp (radialLog x + cosinePerturbation a x)

private theorem smooth_coefficient (a : ℝ) {k : ℕ∞ω} : ContDiffOn ℝ k (coefficient a) disk :=
  Real.contDiff_exp.comp_contDiffOn (smooth_radialLog.add (smooth_oscillation a).contDiffOn)

private theorem coeff_eq {x : Plane} (hx : x ∈ disk) (a : ℝ) :
    coefficient a x = Real.exp (cosinePerturbation a x) / (gap x)^2 := by
  unfold coefficient radialLog
  rw [Real.exp_add, show -2 * Real.log (gap x) = -(Real.log (gap x) + Real.log (gap x)) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log (gap_pos hx)]
  simp [div_eq_mul_inv, pow_two, mul_comm]

private theorem coeff_growth {x : Plane} (hx : x ∈ disk) (a : ℝ) :
    (gap x)⁻¹ ≤ Real.sqrt (coefficient a x) := by
  rw [coeff_eq hx, Real.sqrt_div (Real.exp_pos _).le, Real.sqrt_sq (gap_pos hx).le]
  rw [inv_eq_one_div, div_le_div_iff_of_pos_right (gap_pos hx)]
  exact (Real.le_sqrt (by norm_num) (Real.exp_pos _).le).mpr
    (by simpa using Real.one_le_exp_iff.mpr (osc_nonneg a x))

private theorem coeff_laplacian {a : ℝ} (ha : a ≠ 0) {x : Plane} (hx : x ∈ disk) :
    -(laplacianWithin (fun y => Real.log (coefficient a y)) disk x) /
      (2 * coefficient a x) =
      -(8 - (gap x)^2 * Real.cos (a * x 0)) / (2 * Real.exp (cosinePerturbation a x)) := by
  have hlog : (fun y => Real.log (coefficient a y)) = fun y => radialLog y + cosinePerturbation a y := by
    funext y
    simp [coefficient]
  rw [hlog]
  change -(laplacianWithin (radialLog + cosinePerturbation a) disk x) / _ = _
  rw [ (smooth_radialLog x hx).laplacianWithin_add
    ((smooth_oscillation a).contDiffOn x hx) disk_open.uniqueDiffOn hx,
    laplacian_radial hx, laplacian_osc ha hx, coeff_eq hx]
  field_simp [(gap_pos hx).ne', (Real.exp_pos _).ne']
  ring

private theorem coeff_bounds {a : ℝ} (ha : 1 ≤ a) {x : Plane} (hx : x ∈ disk) :
    -(5 : ℝ) ≤ -(laplacianWithin (fun y => Real.log (coefficient a y)) disk x) /
      (2 * coefficient a x) ∧
    -(laplacianWithin (fun y => Real.log (coefficient a y)) disk x) /
      (2 * coefficient a x) ≤ -(Real.exp 2)⁻¹ := by
  have ha0 : 0 < a := by linarith
  simp only [coeff_laplacian ha0.ne' hx, neg_div]
  have hlow : 1 ≤ Real.exp (cosinePerturbation a x) := Real.one_le_exp_iff.mpr (osc_nonneg a x)
  have hinv : a⁻¹ ≤ 1 := (inv_le_one₀ ha0).mpr ha
  have hsq : (a⁻¹)^2 ≤ 1 := by nlinarith [inv_nonneg.mpr ha0.le]
  have hhigh : Real.exp (cosinePerturbation a x) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr ((osc_le a x).trans (by linarith))
  have hg : (gap x)^2 ≤ 1 := by nlinarith [gap_pos hx, gap_le_one x]
  have h1 : (gap x)^2 * Real.cos (a * x 0) ≤ 1 := by
    simpa using (mul_le_mul_of_nonneg_left (Real.cos_le_one (a * x 0)) (sq_nonneg (gap x))).trans
      (by simpa using hg)
  have h2 : -(1 : ℝ) ≤ (gap x)^2 * Real.cos (a * x 0) := by
    have H := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (a * x 0)) (sq_nonneg (gap x))
    linarith
  have hp : 0 < 2 * Real.exp (cosinePerturbation a x) := by positivity
  constructor
  · rw [neg_le_neg_iff, div_le_iff₀ hp]
    linarith
  · rw [neg_le_neg_iff, le_div_iff₀ hp]
    have HH : (Real.exp 2)⁻¹ * (2 * Real.exp (cosinePerturbation a x)) ≤ 2 := by
      calc
        _ ≤ (Real.exp 2)⁻¹ * (2 * Real.exp 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by field_simp [(Real.exp_pos 2).ne']
    linarith

private theorem zero_mem_disk : (0 : Plane) ∈ disk := by simp [disk]

private noncomputable def axisLine : ℝ → Plane := fun t => 0 + t • axis 0

private theorem axisLine_zero : axisLine 0 = 0 := by simp [axisLine]

private theorem radialAlong_smooth : ContDiffAt ℝ 2 (radialLog ∘ axisLine) 0 := by
  have H : ContDiffAt ℝ 2 radialLog (axisLine 0) := by
    rw [axisLine_zero]
    exact smooth_radialLog.contDiffAt (disk_open.mem_nhds zero_mem_disk)
  exact H.comp 0 (show ContDiff ℝ 2 axisLine from by unfold axisLine; fun_prop).contDiffAt

private theorem oscAlong_smooth (a : ℝ) : ContDiff ℝ 2 (cosinePerturbation a ∘ axisLine) :=
  (smooth_oscillation a).comp (by unfold axisLine; fun_prop)

private theorem radialAlong_first : deriv (radialLog ∘ axisLine) 0 = 0 := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => gap (0 + s • axis 0)) 0 :=
    ((smooth_gap (k := 1)).differentiable (by norm_num) (axisLine 0)).comp 0
      (show DifferentiableAt ℝ axisLine 0 from by unfold axisLine; fun_prop)
  have hg0 : gap ((0 : Plane) + (0 : ℝ) • axis 0) ≠ 0 := by simp [gap]
  change deriv (fun s : ℝ => -2 * Real.log (gap (0 + s • axis 0))) 0 = 0
  rw [deriv_const_mul _ (hd.log hg0), deriv.log hd hg0, deriv_gapAlong]
  simp

private theorem base_second :
    iteratedFDerivWithin ℝ 2 (fun x => Real.exp (radialLog x)) disk 0 ![axis 0, axis 0] = 4 := by
  change iteratedFDerivWithin ℝ 2 (Real.exp ∘ radialLog) disk 0 ![axis 0, axis 0] = 4
  rw [← secondAlong (Real.contDiff_exp.comp_contDiffOn smooth_radialLog) zero_mem_disk (axis 0)]
  change iteratedDeriv 2 (Real.exp ∘ radialLog ∘ axisLine) 0 = 4
  rw [iteratedDeriv_comp_two Real.contDiff_exp.contDiffAt radialAlong_smooth, radialAlong_first]
  change iteratedDeriv 2 Real.exp ((radialLog ∘ axisLine) 0) * (0 : ℝ)^2 +
    deriv Real.exp ((radialLog ∘ axisLine) 0) *
      iteratedDeriv 2 (fun t : ℝ => radialLog (0 + t • axis 0)) 0 = 4
  rw [Real.deriv_exp, radialAlong_second zero_mem_disk]
  simp [axisLine_zero, radialLog, gap]

set_option maxHeartbeats 600000 in
private theorem coefficient_second {a : ℝ} (ha : a ≠ 0) :
    iteratedFDerivWithin ℝ 2 (coefficient a) disk 0 ![axis 0, axis 0] =
      Real.exp (cosinePerturbation a 0) * 3 := by
  rw [← secondAlong (smooth_coefficient a) zero_mem_disk (axis 0)]
  let L : ℝ → ℝ := (radialLog ∘ axisLine) + (cosinePerturbation a ∘ axisLine)
  have hL : ContDiffAt ℝ 2 L 0 := radialAlong_smooth.add (oscAlong_smooth a).contDiffAt
  have h1 : deriv L 0 = 0 := by
    change deriv ((radialLog ∘ axisLine) + (cosinePerturbation a ∘ axisLine)) 0 = 0
    rw [deriv_add (radialAlong_smooth.differentiableAt (by norm_num))
        ((oscAlong_smooth a).contDiffAt.differentiableAt (by norm_num)), radialAlong_first]
    change 0 + deriv (fun s : ℝ => cosinePerturbation a (0 + s • axis 0)) 0 = 0
    rw [deriv_oscAlong]
    simp
  have h2 : iteratedDeriv 2 L 0 = 3 := by
    change iteratedDeriv 2 ((radialLog ∘ axisLine) + (cosinePerturbation a ∘ axisLine)) 0 = 3
    rw [iteratedDeriv_add radialAlong_smooth (oscAlong_smooth a).contDiffAt]
    change iteratedDeriv 2 (fun t : ℝ => radialLog (0 + t • axis 0)) 0 +
      iteratedDeriv 2 (fun t : ℝ => cosinePerturbation a (0 + t • axis 0)) 0 = 3
    rw [radialAlong_second zero_mem_disk, oscAlong_second ha]
    norm_num [gap]
  change iteratedDeriv 2 (Real.exp ∘ L) 0 = _
  rw [iteratedDeriv_comp_two Real.contDiff_exp.contDiffAt hL, h1, h2, Real.deriv_exp]
  simp [L, Function.comp_def, axisLine_zero, radialLog, gap]

private noncomputable def frequency (n : ℕ) : ℝ := (↑(n + 1) : ℝ)

private theorem frequency_ge (n : ℕ) : 1 ≤ frequency n := by
  simp [frequency]

private theorem frequency_nonzero (n : ℕ) : frequency n ≠ 0 :=
  (zero_lt_one.trans_le (frequency_ge n)).ne'

private theorem osc_tendsto_zero (x : Plane) :
    Tendsto (fun n => cosinePerturbation (frequency n) x) atTop (nhds 0) := by
  have hf : Tendsto frequency atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun n => (frequency n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hf
  have hu : Tendsto (fun n => 2 * ((frequency n)⁻¹)^2) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hi.pow 2)
  exact squeeze_zero (fun n => osc_nonneg _ _) (fun n => osc_le _ _) hu

set_option maxHeartbeats 900000 in
/-- An oscillation which vanishes pointwise still changes the Hessian at the origin. -/
private theorem no_smooth_subsequence (φ : ℕ → ℕ) (hφ : StrictMono φ) (f : Plane → ℝ)
    (h : ∀ k : ℕ, ∀ K : Set Plane, IsCompact K → K ⊆ disk →
        TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (coefficient (frequency (φ n))) disk)
          (iteratedFDerivWithin ℝ k f disk) atTop K) : False := by
  have hu (x : Plane) : Tendsto (fun n => cosinePerturbation (frequency (φ n)) x) atTop (nhds 0) :=
    (osc_tendsto_zero x).comp hφ.tendsto_atTop
  have heq : EqOn f (fun x => Real.exp (radialLog x)) disk := by
    intro x hx
    have H := (h 0 {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
      (mem_singleton x)
    have H₀ : Tendsto (fun n => coefficient (frequency (φ n)) x) atTop (nhds (f x)) := by
      simpa [Function.comp_def, iteratedFDerivWithin_zero_apply] using
        (continuous_eval_const (0 : Fin 0 → Plane)).continuousAt.tendsto.comp H
    have Hlim : Tendsto (fun n => coefficient (frequency (φ n)) x) atTop
        (nhds (Real.exp (radialLog x))) := by
      simpa [coefficient, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := radialLog x)).add (hu x))
    exact tendsto_nhds_unique H₀ Hlim
  have H := (h 2 {0} isCompact_singleton (singleton_subset_iff.mpr zero_mem_disk)).tendsto_at
    (mem_singleton (0 : Plane))
  have H₂ := (continuous_eval_const (![axis 0, axis 0] : Fin 2 → Plane)).continuousAt.tendsto.comp H
  have hlim : Tendsto (fun n => Real.exp (cosinePerturbation (frequency (φ n)) 0) * 3) atTop
      (nhds (4 : ℝ)) := by
    simpa [Function.comp_def, coefficient_second (frequency_nonzero _),
      iteratedFDerivWithin_congr heq zero_mem_disk, base_second] using H₂
  have hlim' : Tendsto (fun n => Real.exp (cosinePerturbation (frequency (φ n)) 0) * 3) atTop
      (nhds (3 : ℝ)) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.continuousAt.tendsto.comp (hu 0)).mul tendsto_const_nhds
  have hf := tendsto_nhds_unique hlim hlim'
  norm_num at hf


set_option maxHeartbeats 600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472066.main) := by
  intro h
  let q : ℕ → Plane → ℝ := fun n => coefficient (frequency n)
  have hm : 0 < (Real.exp 2)⁻¹ := inv_pos.mpr (Real.exp_pos 2)
  have hM : (Real.exp 2)⁻¹ ≤ 5 :=
    ((inv_le_one₀ (Real.exp_pos 2)).mpr (Real.one_le_exp_iff.mpr (by norm_num))).trans (by norm_num)
  have hmetric (n : ℕ) : smoothMetric (q n) := by
    refine ⟨smooth_coefficient _, ?_, ?_⟩
    · intro x _
      exact Real.exp_pos _
    exact complete_of_growth (smooth_coefficient (k := 0) _).continuousOn
      fun _ hx => coeff_growth hx (frequency n)
  have hcurv (n : ℕ) (x : Plane) (hx : x ∈ disk) :
      -5 ≤ curvature (q n) x ∧ curvature (q n) x ≤ -(Real.exp 2)⁻¹ :=
    coeff_bounds (frequency_ge n) hx
  obtain ⟨φ, f, hφ, _, hs⟩ := h (Real.exp 2)⁻¹ 5 hm hM q hmetric hcurv
  exact no_smooth_subsequence φ hφ f hs
