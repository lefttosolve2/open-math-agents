import OMAStatements.S_mo_275978

namespace OMA.P_mo_275978

open OMA.S_mo_275978 Complex Metric MeasureTheory Filter
open scoped Topology NNReal

abbrev Mat2Fn : Type := ℂ × ℂ × ℂ × ℂ

def ofMat2Fn (p : Mat2Fn) : Matrix (Fin 2) (Fin 2) ℂ := !![p.1, p.2.1; p.2.2.1, p.2.2.2]

section Extract
open scoped Matrix.Norms.Frobenius

abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def toMat2Fn : Mat2 →L[ℂ] Mat2Fn :=
  { toFun := fun M => (M 0 0, M 0 1, M 1 0, M 1 1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun M => (M 0 0, M 0 1, M 1 0, M 1 1),
         map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : Mat2 →ₗ[ℂ] Mat2Fn) }

lemma of_toMat2Fn (M : Mat2) : ofMat2Fn (toMat2Fn M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma to_ofMat2Fn (p : Mat2Fn) : toMat2Fn (ofMat2Fn p) = p := by
  rcases p with ⟨a, b, c, d⟩; rfl

noncomputable def pairVecLM : (Fin 3 → ℂ) →ₗ[ℂ] ZeroSum 2 where
  toFun u := ⟨fun i => if i = 0 then u else -u, by
    change ∑ i : Fin 2, (if i = 0 then u else -u) = 0; rw [Fin.sum_univ_two]; simp⟩
  map_add' u v := by ext i k; fin_cases i <;> [simp; (dsimp; abel)]
  map_smul' c u := by ext i k; fin_cases i <;> simp

noncomputable def pairVec : (Fin 3 → ℂ) →L[ℂ] ZeroSum 2 :=
  ⟨pairVecLM, LinearMap.continuous_of_finiteDimensional pairVecLM⟩

lemma pairVec_apply (u : Fin 3 → ℂ) (i : Fin 2) :
    (pairVec u).1 i = if i = 0 then u else -u := rfl

lemma pairVec_distinct {u : Fin 3 → ℂ} (hu : u ≠ 0) : pairVec u ∈ DistinctConfig 2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [pairVec_apply] at hij ⊢
  · exfalso; apply hu; ext k
    have hk := congrFun hij k; simp only [Pi.neg_apply] at hk
    exact (mul_eq_zero.mp (by linear_combination hk : (2 : ℂ) * u k = 0)).resolve_left (by norm_num)
  · exfalso; apply hu; ext k
    have hk := congrFun hij k; simp only [Pi.neg_apply] at hk
    exact (mul_eq_zero.mp (by linear_combination -hk : (2 : ℂ) * u k = 0)).resolve_left (by norm_num)

lemma pairVec_neg (u : Fin 3 → ℂ) :
    pairVec (-u) = permuteConfig (Equiv.swap 0 1) (pairVec u) := by
  ext i k; fin_cases i <;> simp [permuteConfig, pairVec_apply]

lemma extract_xMap (h : type_of% @OMA.S_mo_275978.main) :
    ∃ xMap : (Fin 3 → ℂ) → Mat2Fn,
      DifferentiableOn ℂ xMap { u | u ≠ 0 } ∧
      (∀ u, u ≠ 0 → xMap (-u) = xMap u) ∧
      (∀ u, u ≠ 0 → ofMat2Fn (xMap u) ^ 2 = (u 0) ^ 2 • (1 : Mat2)) ∧
      (∀ u, u ≠ 0 → u 0 = 0 → xMap u = 0) := by
  obtain ⟨f, hdiff, hsymm, hprops⟩ := h 2 (by norm_num)
  refine ⟨fun u => toMat2Fn (f (pairVec u)).1, ?_, ?_, ?_, ?_⟩
  · exact toMat2Fn.differentiable.comp_differentiableOn
      (differentiable_fst.comp_differentiableOn
        (hdiff.comp pairVec.differentiable.differentiableOn fun u hu => pairVec_distinct hu))
  · intro u hu
    have hs := congrArg Prod.fst (hsymm (Equiv.swap 0 1) (pairVec u) (pairVec_distinct hu))
    simpa [pairVec_neg] using congrArg toMat2Fn hs
  · intro u hu
    obtain ⟨P, hP, _, _⟩ := (hprops (pairVec u) (pairVec_distinct hu)).1
    have hD : P.1 * ofMat2Fn (toMat2Fn (f (pairVec u)).1) * (P⁻¹).1 = Matrix.diagonal ![u 0, -u 0] := by
      rw [of_toMat2Fn, hP]; ext i j; fin_cases i <;> fin_cases j <;> simp [pairVec_apply]
    have hD2 : (P.1 * ofMat2Fn (toMat2Fn (f (pairVec u)).1) * (P⁻¹).1) ^ 2 =
        (u 0) ^ 2 • (1 : Mat2) := by
      rw [hD, sq, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [sq]
    have hconj : (P.1 * ofMat2Fn (toMat2Fn (f (pairVec u)).1) * (P⁻¹).1) ^ 2 =
        P.1 * ofMat2Fn (toMat2Fn (f (pairVec u)).1) ^ 2 * (P⁻¹).1 := by
      simp only [sq, mul_assoc]; congr 1
      calc ofMat2Fn (toMat2Fn (f (pairVec u)).1) * ((P⁻¹).1 * (P.1 * (ofMat2Fn (toMat2Fn (f (pairVec u)).1) * (P⁻¹).1)))
          = ofMat2Fn (toMat2Fn (f (pairVec u)).1) * (((P⁻¹).1 * P.1) * (ofMat2Fn (toMat2Fn (f (pairVec u)).1) * (P⁻¹).1)) := by
              simp only [mul_assoc]
        _ = ofMat2Fn (toMat2Fn (f (pairVec u)).1) * (ofMat2Fn (toMat2Fn (f (pairVec u)).1) * (P⁻¹).1) := by
              rw [Units.inv_mul, one_mul]
    rw [hconj] at hD2
    simpa [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, Matrix.mul_smul,
      Matrix.smul_mul] using congrArg (fun M => (P⁻¹).1 * M * P.1) hD2
  · intro u hu hu0
    obtain ⟨P, hP, _, _⟩ := (hprops (pairVec u) (pairVec_distinct hu)).1
    have hD : P.1 * ofMat2Fn (toMat2Fn (f (pairVec u)).1) * (P⁻¹).1 = 0 := by
      rw [of_toMat2Fn, hP]; ext i j; fin_cases i <;> fin_cases j <;> simp [pairVec_apply, hu0]
    have h1 : ofMat2Fn (toMat2Fn (f (pairVec u)).1) = 0 := by
      simpa [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul] using
        congrArg (fun M => (P⁻¹).1 * M * P.1) hD
    simpa [to_ofMat2Fn] using congrArg toMat2Fn h1

end Extract

noncomputable def vec3 (a b : ℂ) : Fin 3 → ℂ := a • Pi.single 0 1 + b • Pi.single 1 1

lemma vec3_ne {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : vec3 a b ≠ 0 := fun h0 =>
  h.elim (fun ha => ha (by simpa [vec3] using congrFun h0 0))
    (fun hb => hb (by simpa [vec3] using congrFun h0 1))

lemma g_diff_a {xMap : (Fin 3 → ℂ) → Mat2Fn} (hx : DifferentiableOn ℂ xMap { u | u ≠ 0 })
    {b : ℂ} (hb : b ≠ 0) : Differentiable ℂ (fun z => xMap (vec3 z b)) := fun z =>
  (hx.differentiableAt (isOpen_ne.mem_nhds (vec3_ne (Or.inr hb)))).comp z (by unfold vec3; fun_prop)

lemma g_diff_w {xMap : (Fin 3 → ℂ) → Mat2Fn} (hx : DifferentiableOn ℂ xMap { u | u ≠ 0 })
    {a : ℂ} (ha : a ≠ 0) : Differentiable ℂ (fun w => xMap (vec3 a w)) := fun w =>
  (hx.differentiableAt (isOpen_ne.mem_nhds (vec3_ne (Or.inl ha)))).comp w (by unfold vec3; fun_prop)

lemma deriv_g_bound {xMap : (Fin 3 → ℂ) → Mat2Fn}
    (hx_diff : DifferentiableOn ℂ xMap { u | u ≠ 0 })
    {M : ℝ} (hM : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1, ‖xMap (vec3 p.1 p.2)‖ ≤ M)
    {θ : ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) (1 / 2)) :
    ‖deriv (fun z => xMap (vec3 z (circleMap 0 1 θ))) a‖ ≤ 2 * max M 0 := by
  have hw_ne : circleMap 0 1 θ ≠ 0 := fun h0 => by
    have := norm_circleMap_zero 1 θ; simp [h0] at this
  have hps := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (R := (1 / 2 : ℝ≥0)) (c := a)
    Set.countable_empty (g_diff_a hx_diff hw_ne).continuous.continuousOn
    (fun z _ => (g_diff_a hx_diff hw_ne).differentiableAt) (by norm_num)
  have h1 := (cauchyPowerSeries (fun z => xMap (vec3 z (circleMap 0 1 θ))) a (1 / 2 : ℝ≥0) 1).le_opNorm
    (fun _ => (1 : ℂ))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_one, one_pow, mul_one] at h1
  have h2 := norm_cauchyPowerSeries_le (fun z => xMap (vec3 z (circleMap 0 1 θ))) a ((1 / 2 : ℝ≥0) : ℝ) 1
  have hint_le : ∫ φ in (0 : ℝ)..2 * Real.pi, ‖xMap (vec3 (circleMap a (1 / 2) φ) (circleMap 0 1 θ))‖ ≤
      2 * Real.pi * max M 0 := by
    have hle : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖xMap (vec3 (circleMap a (1 / 2) φ) (circleMap 0 1 θ))‖ ≤ max M 0 :=
      fun φ _ => le_trans (hM ⟨circleMap a (1 / 2) φ, circleMap 0 1 θ⟩ ⟨by
        have hda : dist (circleMap a (1 / 2) φ) a = 1 / 2 := by
          rw [dist_eq_norm, circleMap_sub_center]; simp
        have htr : dist (circleMap a (1 / 2) φ) 0 ≤ dist (circleMap a (1 / 2) φ) a + dist a 0 :=
          dist_triangle _ _ _
        rw [mem_closedBall]; linarith [show dist a 0 < 1 / 2 from ha], by simp [norm_circleMap_zero]⟩)
        (le_max_left M 0)
    calc ∫ φ in (0 : ℝ)..2 * Real.pi, ‖xMap (vec3 (circleMap a (1 / 2) φ) (circleMap 0 1 θ))‖
        ≤ ∫ _ in (0 : ℝ)..2 * Real.pi, max M 0 := intervalIntegral.integral_mono_on (by positivity)
          ((Continuous.norm ((g_diff_a hx_diff hw_ne).continuous.comp
            (continuous_circleMap a (1 / 2)))).intervalIntegrable _ _) intervalIntegrable_const hle
      _ = 2 * Real.pi * max M 0 := by simp [mul_comm]
  rw [hps.hasFPowerSeriesAt.deriv]
  calc ‖(cauchyPowerSeries (fun z => xMap (vec3 z (circleMap 0 1 θ))) a (1 / 2 : ℝ≥0) 1) (fun _ => 1)‖
      ≤ ‖cauchyPowerSeries (fun z => xMap (vec3 z (circleMap 0 1 θ))) a (1 / 2 : ℝ≥0) 1‖ := h1
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
        ‖xMap (vec3 (circleMap a (1 / 2) φ) (circleMap 0 1 θ))‖) * |(1 / 2 : ℝ)|⁻¹ ^ 1 := by simpa using h2
    _ ≤ ((2 * Real.pi)⁻¹ * (2 * Real.pi * max M 0)) * |(1 / 2 : ℝ)|⁻¹ ^ 1 := by gcongr
    _ = 2 * max M 0 := by have := Real.pi_pos; norm_num; field_simp

lemma circle_integrand_cont {xMap : (Fin 3 → ℂ) → Mat2Fn}
    (hx_diff : DifferentiableOn ℂ xMap { u | u ≠ 0 }) (a : ℂ) :
    Continuous (fun θ : ℝ => deriv (circleMap 0 1) θ •
      ((circleMap 0 1 θ)⁻¹ • xMap (vec3 a (circleMap 0 1 θ)))) := by
  have hw_ne : ∀ θ : ℝ, circleMap 0 1 θ ≠ 0 := fun θ h0 => by
    have := norm_circleMap_zero 1 θ; simp [h0] at this
  simp_rw [deriv_circleMap]
  refine Continuous.smul ((continuous_circleMap 0 1).mul continuous_const)
    (Continuous.smul (Continuous.inv₀ (continuous_circleMap 0 1) hw_ne)
      (hx_diff.continuousOn.comp_continuous (by simp only [vec3]; fun_prop)
        fun θ => vec3_ne (Or.inr (hw_ne θ))))

lemma circle_deriv_meas {xMap : (Fin 3 → ℂ) → Mat2Fn}
    (hx_diff : DifferentiableOn ℂ xMap { u | u ≠ 0 }) :
    AEStronglyMeasurable (fun θ : ℝ => deriv (circleMap 0 1) θ •
      ((circleMap 0 1 θ)⁻¹ • deriv (fun z => xMap (vec3 z (circleMap 0 1 θ))) 0))
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
  have hw_ne : ∀ θ : ℝ, circleMap 0 1 θ ≠ 0 := fun θ h0 => by
    have := norm_circleMap_zero 1 θ; simp [h0] at this
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ =>
    (Continuous.const_smul ((circle_integrand_cont hx_diff (((n + 1 : ℕ) : ℂ)⁻¹)).sub
      (circle_integrand_cont hx_diff 0)) ((n + 1 : ℕ) : ℂ)).aestronglyMeasurable)
    (ae_of_all _ fun θ => ?_)
  have hd : HasDerivAt (fun z => deriv (circleMap 0 1) θ •
      ((circleMap 0 1 θ)⁻¹ • xMap (vec3 z (circleMap 0 1 θ))))
      (deriv (circleMap 0 1) θ • ((circleMap 0 1 θ)⁻¹ •
        deriv (fun z => xMap (vec3 z (circleMap 0 1 θ))) 0)) 0 :=
    (((g_diff_a hx_diff (hw_ne θ)).differentiableAt.hasDerivAt).const_smul
      (circleMap 0 1 θ)⁻¹).const_smul (deriv (circleMap 0 1) θ)
  have htend : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    have heq : (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ)⁻¹‖) = (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) := by
      ext n; rw [norm_inv]; congr 1; exact Complex.norm_natCast (n + 1)
    rw [heq]; exact hreal
  simpa [Function.comp_def, slope_def_module, sub_zero, inv_inv] using
    (hasDerivAt_iff_tendsto_slope.mp hd).comp htend

lemma circle_diff_at_zero {xMap : (Fin 3 → ℂ) → Mat2Fn}
    (hx_diff : DifferentiableOn ℂ xMap { u | u ≠ 0 }) :
    ∃ d : Mat2Fn, HasDerivAt (fun a => ∮ w in C(0, 1), w⁻¹ • xMap (vec3 a w)) d 0 := by
  have hg_cont : ContinuousOn (fun p : ℂ × ℂ => xMap (vec3 p.1 p.2)) (closedBall 0 1 ×ˢ sphere 0 1) :=
    hx_diff.continuousOn.comp (by unfold vec3; fun_prop) fun p hp =>
      vec3_ne (Or.inr fun h0 => by have := hp.2; simp [h0] at this)
  obtain ⟨M, hM⟩ := (isCompact_closedBall 0 1 |>.prod (isCompact_sphere 0 1)).exists_bound_of_continuousOn hg_cont
  have hw_ne : ∀ θ : ℝ, circleMap 0 1 θ ≠ 0 := fun θ h0 => by
    have := norm_circleMap_zero 1 θ; simp [h0] at this
  have hH_diff : ∀ (θ : ℝ) (a : ℂ), a ∈ ball (0 : ℂ) (1 / 2) →
      HasDerivAt (fun z => deriv (circleMap 0 1) θ • ((circleMap 0 1 θ)⁻¹ • xMap (vec3 z (circleMap 0 1 θ))))
        (deriv (circleMap 0 1) θ • ((circleMap 0 1 θ)⁻¹ •
          deriv (fun z => xMap (vec3 z (circleMap 0 1 θ))) a)) a :=
    fun θ a _ => (((g_diff_a hx_diff (hw_ne θ)).differentiableAt.hasDerivAt).const_smul
      (circleMap 0 1 θ)⁻¹).const_smul (deriv (circleMap 0 1) θ)
  have hH'_bound : ∀ (θ : ℝ) (a : ℂ), a ∈ ball (0 : ℂ) (1 / 2) →
      ‖deriv (circleMap 0 1) θ • ((circleMap 0 1 θ)⁻¹ •
        deriv (fun z => xMap (vec3 z (circleMap 0 1 θ))) a)‖ ≤ 2 * max M 0 := fun θ a ha => by
    calc ‖deriv (circleMap 0 1) θ • ((circleMap 0 1 θ)⁻¹ •
            deriv (fun z => xMap (vec3 z (circleMap 0 1 θ))) a)‖
        = ‖deriv (circleMap 0 1) θ‖ * (‖(circleMap 0 1 θ)⁻¹‖ *
          ‖deriv (fun z => xMap (vec3 z (circleMap 0 1 θ))) a‖) := by simp [norm_smul]
      _ = ‖deriv (fun z => xMap (vec3 z (circleMap 0 1 θ))) a‖ := by
          simp [deriv_circleMap, norm_circleMap_zero]
      _ ≤ 2 * max M 0 := deriv_g_bound hx_diff hM ha
  have h_int_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0 : ℂ) (by norm_num))
    (Eventually.of_forall fun a => (circle_integrand_cont hx_diff a).aestronglyMeasurable)
    ((circle_integrand_cont hx_diff 0).intervalIntegrable _ _) (circle_deriv_meas hx_diff)
    (ae_of_all _ fun θ _ a ha => hH'_bound θ a ha)
    intervalIntegrable_const (ae_of_all _ fun θ _ a ha => hH_diff θ a ha)).2
  exact ⟨_, by simpa only [circleIntegral] using h_int_deriv⟩

theorem disproof_aux (h : type_of% @OMA.S_mo_275978.main) : False := by
  obtain ⟨xMap, hx_diff, hx_even, hx_sq, hx_zero⟩ := extract_xMap h
  let G : ℂ → Mat2Fn := fun a => ∮ w in C(0, 1), w⁻¹ • xMap (vec3 a w)
  have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hG_ne : ∀ a ≠ 0, G a = (2 * ↑Real.pi * Complex.I) • xMap (vec3 a 0) := fun a ha => by
    have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := 0) (w := 0)
      Set.countable_empty (mem_ball_self zero_lt_one) (g_diff_w hx_diff ha).continuous.continuousOn
      fun w _ => (g_diff_w hx_diff ha).differentiableAt
    simpa only [G, sub_zero] using hc
  have hG0 : G 0 = 0 := by
    have hcongr : ∀ w ∈ sphere (0 : ℂ) 1, w⁻¹ • xMap (vec3 0 w) = 0 := fun w hw => by
      have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
      simp [hx_zero (vec3 0 w) (vec3_ne (Or.inr hw0)) (by simp [vec3])]
    rw [show G 0 = ∮ w in C(0, 1), w⁻¹ • xMap (vec3 0 w) from rfl,
      circleIntegral.integral_congr zero_le_one hcongr]
    simp [circleIntegral]
  have hG_even : ∀ a, G (-a) = G a := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · rw [hG_ne (-a) (neg_ne_zero.mpr ha), hG_ne a ha, (by simp [vec3] : vec3 (-a) 0 = -vec3 a 0),
        hx_even (vec3 a 0) (vec3_ne (Or.inl ha))]
  obtain ⟨d, hdG⟩ := circle_diff_at_zero hx_diff
  have hdG_neg : HasDerivAt G (-d) 0 := by
    have hd0' : HasDerivAt G d (-0 : ℂ) := by rwa [neg_zero]
    have hcomp := hd0'.scomp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    rw [show G ∘ Neg.neg = G from funext hG_even] at hcomp
    simpa only [neg_smul, one_smul] using hcomp
  have hd0 : d = 0 := by
    have h2 : (2 : ℂ) • d = 0 := by
      calc (2 : ℂ) • d = d + d := two_smul ℂ _
        _ = d + (-d) := by nth_rw 2 [hdG.unique hdG_neg]
        _ = 0 := add_neg_cancel _
    simpa [smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) h2
  rw [hd0] at hdG
  have htend : Tendsto (fun a : ℂ => a⁻¹ • G a) (𝓝[≠] 0) (𝓝 (0 : Mat2Fn)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hdG).congr fun a => ?_
    rw [slope_def_module, sub_zero]
    change a⁻¹ • (G a - G 0) = a⁻¹ • G a
    rw [hG0, sub_zero]
  have htend_sq : Tendsto (fun a : ℂ => ofMat2Fn (a⁻¹ • G a) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun X : Mat2Fn => ofMat2Fn X ^ 2) := by
      unfold ofMat2Fn
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
    have h0 : ofMat2Fn (0 : Mat2Fn) ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ofMat2Fn, sq, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [Function.comp_def, h0] using hc.continuousAt.tendsto.comp htend
  have hconst : Tendsto (fun _ : ℂ => ((2 * ↑Real.pi * Complex.I) ^ 2) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    refine htend_sq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : a ≠ 0 := ha
    rw [hG_ne a ha']
    have hsm : ofMat2Fn (a⁻¹ • (2 * ↑Real.pi * Complex.I) • xMap (vec3 a 0)) =
        (a⁻¹ * (2 * ↑Real.pi * Complex.I)) • ofMat2Fn (xMap (vec3 a 0)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ofMat2Fn, mul_assoc]
    rw [hsm, sq, Matrix.smul_mul, Matrix.mul_smul, ← sq,
      hx_sq (vec3 a 0) (vec3_ne (Or.inl ha')), (by simp [vec3] : vec3 a 0 0 = a), smul_smul, smul_smul]
    have hinv : a⁻¹ * (2 * ↑Real.pi * Complex.I) * (a⁻¹ * (2 * ↑Real.pi * Complex.I)) * a ^ 2 =
        (2 * ↑Real.pi * Complex.I) ^ 2 := by field_simp
    rw [hinv]
  have hzero := tendsto_const_nhds_iff.mp hconst
  have h1 := congrArg (((2 * ↑Real.pi * Complex.I) ^ 2)⁻¹ • ·) hzero
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 h2pi), one_smul, smul_zero] at h1
  exact one_ne_zero h1

end OMA.P_mo_275978

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275978.main) := OMA.P_mo_275978.disproof_aux
