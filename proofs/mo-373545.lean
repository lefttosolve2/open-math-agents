import OMAStatements.S_mo_373545
open MeasureTheory Set Metric
open OMA.S_mo_373545

namespace OMA.X_mo_373545

variable {n : ℕ}

abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def phi0 (x : Sp n) : ℝ := ‖x‖ ^ 2

noncomputable def Rf (n : ℕ) (x : Sp n) : ℝ :=
  2 * n / ‖x‖ ^ 2 - (‖x‖ ^ 2) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 2)

lemma phi0_smooth : ContDiff ℝ ⊤ (phi0 (n := n)) := contDiff_norm_sq ℝ

lemma phi0_grad (x : Sp n) : gradient phi0 x = (2:ℝ) • x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have e : InnerProductSpace.toDual ℝ (Sp n) ((2:ℝ) • x) = 2 • innerSL ℝ x := by
    ext y; rw [InnerProductSpace.toDual_apply_apply]; simp [real_inner_smul_left]
  rw [e]; exact h

lemma Nexp (hn : 3 ≤ n) : 0 < (2 * (n : ℝ)) / ((n : ℝ) - 2) - 2 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [sub_pos, lt_div_iff₀ (by linarith)]; linarith

lemma Rf_nonneg (hn : 3 ≤ n) (x : Sp n) (hx : x ∈ ball (0 : Sp n) 1) : 0 ≤ Rf n x := by
  have hx' : ‖x‖ < 1 := by simpa using hx
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold Rf
  by_cases h0 : ‖x‖ = 0
  · rw [h0]; simp [Real.zero_rpow (Nexp hn).ne']
  · have hp : 0 < ‖x‖ ^ 2 := by positivity
    have hle : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have h1 : (‖x‖ ^ 2) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 2) ≤ 1 :=
      Real.rpow_le_one hp.le hle (Nexp hn).le
    have h2 : 2 * (n:ℝ) ≤ 2 * n / ‖x‖ ^ 2 := by
      rw [le_div_iff₀ hp]; nlinarith
    linarith

lemma Rf_mul (hn : 3 ≤ n) (x : Sp n) (hx : x ≠ 0) :
    Rf n x * phi0 x + (phi0 x) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 1) = 2 * n := by
  have hp : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
  unfold Rf phi0
  have e : (‖x‖ ^ 2) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 1) =
      (‖x‖ ^ 2) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 2) * ‖x‖ ^ 2 := by
    rw [show (2 * (n : ℝ)) / ((n : ℝ) - 2) - 1 = ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 2) + 1 by ring,
      Real.rpow_add_one hp.ne']
  rw [e]; field_simp; ring

lemma Rf_meas : Measurable (Rf n) := by unfold Rf; fun_prop

lemma Rf_int (hn : 3 ≤ n) : IntegrableOn (Rf n) (ball (0 : Sp n) 1) := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  refine integrableOn_ball_of_norm_le_rpow (C := 2 * n + 1) (α := 2) (by simp; omega)
    (by simp; linarith) ?_ Rf_meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hx' : ‖x‖ < 1 := by simpa using hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Rf_nonneg hn x hx)]
  by_cases h0 : ‖x‖ = 0
  · unfold Rf; rw [h0]; simp [Real.zero_rpow (Nexp hn).ne']
  · have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
    have e : ‖x‖ ^ (-(2:ℝ)) = 1 / ‖x‖ ^ 2 := by
      rw [Real.rpow_neg hp.le]; norm_cast; rw [one_div]
    rw [e]
    have hge : 1 ≤ 1 / ‖x‖ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    unfold Rf
    have h1 : 0 ≤ (‖x‖ ^ 2) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 2) := by positivity
    have h2 : 2 * (n:ℝ) / ‖x‖ ^ 2 = 2 * n * (1 / ‖x‖ ^ 2) := by ring
    rw [h2]; nlinarith

/-- tangent inequality for t ↦ |t|^N / N at a ≥ 0 -/
lemma tangent (N a b : ℝ) (hN : 1 < N) (ha : 0 ≤ a) :
    a ^ N + N * a ^ (N - 1) * b ≤ |a + b| ^ N := by
  rcases eq_or_lt_of_le ha with h0 | hpos
  · subst h0; simp [Real.zero_rpow (by linarith : N - 1 ≠ 0), Real.zero_rpow (by linarith : N ≠ 0)]
    positivity
  · by_cases hab : 0 ≤ a + b
    · rw [abs_of_nonneg hab]
      have hs : -1 ≤ b / a := by rw [le_div_iff₀ hpos]; linarith
      have hb := one_add_mul_self_le_rpow_one_add hs hN.le
      have e1 : a + b = a * (1 + b / a) := by field_simp
      rw [e1, Real.mul_rpow ha (by linarith)]
      have e2 : a ^ N = a ^ (N - 1) * a := by
        rw [← Real.rpow_add_one hpos.ne']; ring_nf
      have hpow : 0 < a ^ N := Real.rpow_pos_of_pos hpos N
      calc a ^ N + N * a ^ (N - 1) * b = a ^ N * (1 + N * (b / a)) := by
            rw [e2]; field_simp
        _ ≤ a ^ N * (1 + b / a) ^ N := mul_le_mul_of_nonneg_left hb hpow.le
    · replace hab : a + b < 0 := not_le.mp hab
      have h1 : a ^ N + N * a ^ (N - 1) * b ≤ 0 := by
        have e2 : a ^ N = a ^ (N - 1) * a := by
          rw [← Real.rpow_add_one hpos.ne']; ring_nf
        have hq : 0 < a ^ (N - 1) := Real.rpow_pos_of_pos hpos _
        rw [e2]
        have : a + N * b ≤ 0 := by nlinarith
        nlinarith
      exact h1.trans (by positivity)


lemma fderiv_coord (ψ : Sp n → ℝ) (x : Sp n) :
    fderiv ℝ ψ x x = ∑ i, x i * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
  have e := congrArg (fderiv ℝ ψ x) ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x).symm
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

lemma ibp (ψ : Sp n → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, fderiv ℝ ψ x x = -(n:ℝ) * ∫ x, ψ x := by
  have hcf : Continuous (fun x => fderiv ℝ ψ x) := hψ.continuous_fderiv (by norm_num)
  have hint : ∀ i, Integrable (fun x : Sp n => x i * fderiv ℝ ψ x (EuclideanSpace.single i 1)) := by
    intro i
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((EuclideanSpace.proj i : Sp n →L[ℝ] ℝ).continuous).mul (hcf.clm_apply continuous_const)
    · refine hc.mono' fun x hx => support_fderiv_subset ℝ (fun h => hx ?_)
      simp [h]
  simp_rw [fderiv_coord ψ]
  rw [integral_finset_sum _ (fun i _ => hint i)]
  have key : ∀ i : Fin n, ∫ x : Sp n, x i * fderiv ℝ ψ x (EuclideanSpace.single i 1) = -∫ x, ψ x := by
    intro i
    have hp : ∀ x, fderiv ℝ (fun y : Sp n => y i) x = (EuclideanSpace.proj i : Sp n →L[ℝ] ℝ) := fun x =>
      (EuclideanSpace.proj i : Sp n →L[ℝ] ℝ).fderiv
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y : Sp n => y i) (g := ψ) (v := EuclideanSpace.single i 1) ?_ (hint i) ?_
      (fun x _ => (EuclideanSpace.proj i : Sp n →L[ℝ] ℝ).differentiableAt)
      (fun x _ => (hψ.differentiable (by norm_num)) x)
    · rw [h]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [hp]
    · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · simp only [hp]; exact continuous_const.mul hψ.continuous
      · exact hc.mul_left
    · refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
      exact (EuclideanSpace.proj i : Sp n →L[ℝ] ℝ).continuous.mul hψ.continuous
  rw [Finset.sum_congr rfl (fun i _ => key i)]
  simp


lemma grad_inner (ψ : Sp n → ℝ) (x v : Sp n) : inner ℝ v (gradient ψ x) = fderiv ℝ ψ x v := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

lemma grad_zero_out (ψ : Sp n → ℝ) (x : Sp n) (hx : x ∉ tsupport ψ) :
    ψ x = 0 ∧ gradient ψ x = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hx, ?_⟩
  have : fderiv ℝ ψ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  rw [gradient, this, map_zero]

lemma grad_add (f g : Sp n → ℝ) (x : Sp n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (f + g) x = gradient f x + gradient g x := by
  rw [gradient, gradient, gradient,
    show fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x from (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv,
    map_add]

lemma ae_ne0 (hn : 3 ≤ n) : ∀ᵐ x ∂(volume : Measure (Sp n)), x ≠ 0 := by
  have : Nontrivial (Sp n) := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    rw [finrank_euclideanSpace_fin]; omega
  rw [ae_iff]; simp

lemma intOn_cont (h : Sp n → ℝ) (hh : Continuous h) : IntegrableOn h (ball (0 : Sp n) 1) :=
  (hh.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

lemma intOn_R (hn : 3 ≤ n) (h : Sp n → ℝ) (hh : Continuous h) :
    IntegrableOn (fun x => Rf n x * h x) (ball (0 : Sp n) 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Sp n) 1).exists_bound_of_continuousOn hh.continuousOn
  have := (Rf_int hn).mul_bdd (c := C) hh.aestronglyMeasurable.restrict ?_
  · exact this
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)

end OMA.X_mo_373545

open OMA.X_mo_373545

theorem OMA.solution : type_of% @OMA.S_mo_373545.main := by
  intro n hn U N
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : 1 < N := by
    show 1 < (2 * (n : ℝ)) / ((n : ℝ) - 2)
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hc0 : ((n : ℝ) - 2) / (2 * (n : ℝ)) * N = 1 := by
    show ((n : ℝ) - 2) / (2 * (n : ℝ)) * ((2 * (n : ℝ)) / ((n : ℝ) - 2)) = 1
    have h1 : (n:ℝ) - 2 ≠ 0 := by linarith
    have h2 : (n:ℝ) ≠ 0 := by linarith
    field_simp
  have hc0pos : 0 ≤ ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
    apply div_nonneg <;> linarith
  -- the weak-form integrand
  have hG : ∀ ψ : Sp n → ℝ, ∀ x : Sp n, x ≠ 0 →
      inner ℝ (gradient phi0 x) (gradient ψ x) + Rf n x * phi0 x * ψ x + (phi0 x) ^ (N - 1) * ψ x =
        2 * fderiv ℝ ψ x x + 2 * n * ψ x := by
    intro ψ x hx
    rw [phi0_grad, real_inner_smul_left, grad_inner]
    have := Rf_mul hn x hx
    have e : Rf n x * phi0 x * ψ x + phi0 x ^ (N - 1) * ψ x =
        (Rf n x * phi0 x + phi0 x ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2) - 1)) * ψ x := by ring
    rw [add_assoc, e, this]
  have hweak : ∀ ψ : Sp n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x in U, (inner ℝ (gradient phi0 x) (gradient ψ x) + Rf n x * phi0 x * ψ x +
        (phi0 x) ^ (N - 1) * ψ x) = 0 := by
    intro ψ hψ hcs hts
    have hcf : Continuous (fun x => fderiv ℝ ψ x x) :=
      (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_id
    have hint1 : Integrable (fun x => fderiv ℝ ψ x x) := by
      refine hcf.integrable_of_hasCompactSupport (hcs.mono' fun x hx => support_fderiv_subset ℝ (fun h => hx ?_))
      simp [h]
    have hint2 : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
    · rw [integral_congr_ae ((ae_ne0 hn).mono fun x hx => hG ψ x hx),
        integral_add (hint1.const_mul 2) (hint2.const_mul _), integral_const_mul, integral_const_mul,
        ibp ψ hψ hcs]
      ring
    · obtain ⟨h1, h2⟩ := grad_zero_out ψ x (fun h => hx (hts h))
      rw [h1, h2]; simp
  refine ⟨Rf n, phi0, Rf_int hn, fun x hx => by linarith [Rf_nonneg hn x hx], phi0_smooth,
    fun x hx => ?_, fun x hx => ?_, hweak, ?_, ?_⟩
  · have : ‖x‖ ≤ 1 := by simpa using hx
    exact ⟨by unfold phi0; positivity, by unfold phi0; nlinarith [norm_nonneg x]⟩
  · have : ‖x‖ = 1 := by simpa using hx
    unfold phi0; rw [this]; norm_num
  · intro ψ hψ hcs hts
    have hd0 : Differentiable ℝ (phi0 (n := n)) := phi0_smooth.differentiable (by simp)
    have hdψ : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
    have hgsum : ∀ x, gradient ((phi0 (n := n)) + ψ) x = gradient phi0 x + gradient ψ x :=
      fun x => grad_add _ _ x (hd0 x) (hdψ x)
    have hg0 : gradient (phi0 (n := n)) = fun x => (2:ℝ) • x := funext phi0_grad
    have hgψ : Continuous (gradient ψ) := by
      have e : gradient ψ = fun x => (InnerProductSpace.toDual ℝ (Sp n)).symm (fderiv ℝ ψ x) := rfl
      rw [e]
      exact (InnerProductSpace.toDual ℝ (Sp n)).symm.continuous.comp (hψ.continuous_fderiv (by norm_num))
    have hc0' : Continuous (phi0 (n := n)) := phi0_smooth.continuous
    have hNnn : 0 ≤ N := by linarith
    set c0 : ℝ := ((n : ℝ) - 2) / (2 * (n : ℝ)) with hc0def
    set G : Sp n → ℝ := fun x => inner ℝ (gradient phi0 x) (gradient ψ x) + Rf n x * phi0 x * ψ x +
        (phi0 x) ^ (N - 1) * ψ x with hGdef
    set eA : Sp n → ℝ := fun x => (1 / 2 : ℝ) * (‖gradient phi0 x‖ ^ 2 + Rf n x * (phi0 x) ^ 2) +
        c0 * |phi0 x| ^ N with heA
    set eB : Sp n → ℝ := fun x => (1 / 2 : ℝ) * (‖gradient ((phi0 (n := n)) + ψ) x‖ ^ 2 + Rf n x * (((phi0 (n := n)) + ψ) x) ^ 2) +
        c0 * |((phi0 (n := n)) + ψ) x| ^ N with heB
    have hpt : ∀ x ∈ U, eA x + G x ≤ eB x := by
      intro x hx
      have hR := Rf_nonneg hn x hx
      have hp : 0 ≤ phi0 x := by unfold phi0; positivity
      have ht := tangent N (phi0 x) (ψ x) hN1 hp
      have e1 : c0 * (phi0 x ^ N + N * phi0 x ^ (N - 1) * ψ x) = c0 * phi0 x ^ N + phi0 x ^ (N - 1) * ψ x := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, hc0, one_mul]
      have e2 := mul_le_mul_of_nonneg_left ht hc0pos
      simp only [eA, eB, G, hgsum, Pi.add_apply, norm_add_sq_real, abs_of_nonneg hp]
      nlinarith [norm_nonneg (gradient ψ x), sq_nonneg (ψ x), mul_nonneg hR (sq_nonneg (ψ x))]
    have hcf : Continuous (fun x => fderiv ℝ ψ x x) :=
      (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_id
    have hint1 : Integrable (fun x => fderiv ℝ ψ x x) := by
      refine hcf.integrable_of_hasCompactSupport (hcs.mono' fun x hx => support_fderiv_subset ℝ (fun h => hx ?_))
      simp [h]
    have hint2 : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcs
    have iG : IntegrableOn G U := by
      refine (((hint1.const_mul 2).add (hint2.const_mul (2 * (n:ℝ)))).congr ?_).integrableOn
      filter_upwards [ae_ne0 hn] with x hx
      exact (hG ψ x hx).symm
    have iA : IntegrableOn eA U := by
      have h1 : IntegrableOn (fun x => (1 / 2 : ℝ) * ‖gradient phi0 x‖ ^ 2) U :=
        intOn_cont _ (by rw [hg0]; fun_prop)
      have h2 := (intOn_R hn (fun x => (phi0 x) ^ 2) (by fun_prop)).const_mul (1 / 2 : ℝ)
      have h3 : IntegrableOn (fun x => c0 * |phi0 x| ^ N) U :=
        intOn_cont _ (continuous_const.mul ((continuous_abs.comp hc0').rpow_const fun _ => Or.inr hNnn))
      refine ((h1.add h2).add h3).congr_fun (fun x _ => ?_) measurableSet_ball
      simp only [eA, Pi.add_apply]; ring
    have iB : IntegrableOn eB U := by
      have hcB : Continuous (fun x => ‖gradient ((phi0 (n := n)) + ψ) x‖ ^ 2) := by
        simp only [hgsum, hg0]; fun_prop
      have h1 : IntegrableOn (fun x => (1 / 2 : ℝ) * ‖gradient ((phi0 (n := n)) + ψ) x‖ ^ 2) U :=
        intOn_cont _ (continuous_const.mul hcB)
      have hcs' : Continuous ((phi0 (n := n)) + ψ) := hc0'.add hψ.continuous
      have h2 := (intOn_R hn (fun x => (((phi0 (n := n)) + ψ) x) ^ 2) (by fun_prop)).const_mul (1 / 2 : ℝ)
      have h3 : IntegrableOn (fun x => c0 * |((phi0 (n := n)) + ψ) x| ^ N) U :=
        intOn_cont _ (continuous_const.mul ((continuous_abs.comp hcs').rpow_const fun _ => Or.inr hNnn))
      refine ((h1.add h2).add h3).congr_fun (fun x _ => ?_) measurableSet_ball
      simp only [eB, Pi.add_apply]; ring
    have hmono := setIntegral_mono_on (iA.add iG) iB measurableSet_ball hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add iA iG, hweak ψ hψ hcs hts, add_zero] at hmono
    exact hmono
  · rintro ⟨c, hc, hae⟩
    set r : ℝ := min (1 / 2) (Real.sqrt c / 2) with hr
    have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
    have hsub : ball (0 : Sp n) r ⊆ U := ball_subset_ball (by have := min_le_left (1/2 : ℝ) (Real.sqrt c / 2); linarith)
    have h1 : ∀ᵐ x ∂(volume.restrict (ball (0 : Sp n) r)), c ≤ phi0 x := ae_restrict_of_ae_restrict_of_subset hsub hae
    have h2 : ∀ᵐ x ∂(volume.restrict (ball (0 : Sp n) r)), False := by
      filter_upwards [h1, ae_restrict_mem measurableSet_ball] with x hx hxb
      have hxr : ‖x‖ < r := by simpa using hxb
      have hr2 : r ≤ Real.sqrt c / 2 := min_le_right _ _
      have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have : phi0 x < c := by
        unfold phi0
        have : ‖x‖ < Real.sqrt c / 2 := lt_of_lt_of_le hxr hr2
        nlinarith [norm_nonneg x, Real.sqrt_nonneg c]
      linarith
    have h3 : volume.restrict (ball (0 : Sp n) r) = 0 := by
      rw [← ae_eq_bot]; exact Filter.eventually_false_iff_eq_bot.1 h2
    rw [Measure.restrict_eq_zero] at h3
    exact (measure_ball_pos volume (0 : Sp n) hr0).ne' h3
