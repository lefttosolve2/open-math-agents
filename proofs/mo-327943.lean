import OMAStatements.S_mo_327943

open OMA.S_mo_327943 Set Filter Topology
open scoped ContDiff BigOperators

namespace OMA_mo_327943_Proof

/-! ### Part 1: Calculus helpers (left-derivative at min, 2nd derivative at local min, Laplacian linearity) -/

private lemma deriv_nonpos_of_isMinOn_Icc {f : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hdiff : DifferentiableAt ℝ f t₀) (hmin : ∀ t ∈ Icc (0 : ℝ) t₀, f t₀ ≤ f t) :
    deriv f t₀ ≤ 0 := by
  have hlim := hdiff.hasDerivAt.tendsto_slope_zero_left
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht₀)] with h hh
  have hmem : t₀ + h ∈ Icc (0 : ℝ) t₀ := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hnum : 0 ≤ f (t₀ + h) - f t₀ := sub_nonneg.mpr (hmin (t₀ + h) hmem)
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.2.le) hnum

private lemma contDiffAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x := by
  have h1 : ContDiffAt ℝ 1 (fun s => fderiv ℝ f s 1) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact h1

private lemma continuousAt_deriv_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (deriv (deriv f)) x := by
  have h1 := contDiffAt_deriv_of_two hf
  have h2 : ContDiffAt ℝ 0 (fun s => fderiv ℝ (deriv f) s 1) x :=
    (h1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const
  exact h2.continuousAt

private lemma iteratedDeriv_two_nonneg_of_isLocalMin {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (hmin : IsLocalMin g 0) :
    0 ≤ iteratedDeriv 2 g 0 := by
  by_contra hlt
  push_neg at hlt
  have h0 : deriv g 0 = 0 := hmin.deriv_eq_zero
  have h2eq : iteratedDeriv 2 g 0 = deriv (deriv g) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2eq] at hlt
  obtain ⟨u, hu_mem, hu_cd⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  have hcont2 : ContinuousAt (deriv (deriv g)) 0 := continuousAt_deriv_deriv_of_two hg
  have hneg_ev : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (deriv g) s < 0 :=
    hcont2.eventually (gt_mem_nhds hlt)
  have hmin_ev : ∀ᶠ s in 𝓝 (0 : ℝ), g 0 ≤ g s := hmin
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ u ∧ deriv (deriv g) s < 0 ∧ g 0 ≤ g s :=
    Filter.Eventually.and hu_mem (hneg_ev.and hmin_ev)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hall
  have hIcc_sub : Icc (0 : ℝ) (δ / 2) ⊆ Metric.ball (0 : ℝ) δ := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  have hcd_on : ContDiffOn ℝ 2 g (Icc (0 : ℝ) (δ / 2)) :=
    hu_cd.mono fun s hs => (hδ_ball (hIcc_sub hs)).1
  have hcont_g' : ContinuousOn (deriv g) (Icc (0 : ℝ) (δ / 2)) := fun s hs => by
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := hIcc_sub hs
    have hcd_s : ContDiffAt ℝ 2 g s :=
      hu_cd.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hs_ball)
        fun y hy => (hδ_ball hy).1)
    exact (contDiffAt_deriv_of_two hcd_s).continuousAt.continuousWithinAt
  have hanti_g' : StrictAntiOn (deriv g) (Icc (0 : ℝ) (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2)) hcont_g' fun s hs => by
      rw [interior_Icc] at hs
      exact (hδ_ball (hIcc_sub ⟨hs.1.le, hs.2.le⟩)).2.1
  have hanti_g : StrictAntiOn g (Icc (0 : ℝ) (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2)) hcd_on.continuousOn fun s hs => by
      rw [interior_Icc] at hs
      have hlt' := hanti_g' ⟨le_refl 0, by linarith⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
      linarith [h0]
  have hlt_val := hanti_g ⟨le_refl 0, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith : (0 : ℝ) < δ / 2)
  have hge_val := (hδ_ball (hIcc_sub ⟨by linarith, le_refl _⟩)).2.2
  linarith

private lemma iteratedDeriv_two_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun s => f s + g s) 0 = iteratedDeriv 2 f 0 + iteratedDeriv 2 g 0 := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hsum : deriv (fun s => f s + g s) =ᶠ[𝓝 0] fun s => deriv f s + deriv g s := by
    obtain ⟨u, hu_mem, hu_f⟩ := hf.contDiffOn le_rfl (by simp)
    obtain ⟨v, hv_mem, hv_g⟩ := hg.contDiffOn le_rfl (by simp)
    have hopen : IsOpen (interior u ∩ interior v) := isOpen_interior.inter isOpen_interior
    have h0 : (0 : ℝ) ∈ interior u ∩ interior v :=
      ⟨mem_interior_iff_mem_nhds.mpr hu_mem, mem_interior_iff_mem_nhds.mpr hv_mem⟩
    filter_upwards [hopen.mem_nhds h0] with s hs
    have hfs : DifferentiableAt ℝ f s :=
      ((hu_f.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hs.1) interior_subset)).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt (by simp)
    have hgs : DifferentiableAt ℝ g s :=
      ((hv_g.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hs.2) interior_subset)).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt (by simp)
    exact deriv_add hfs hgs
  rw [hsum.deriv_eq]
  exact deriv_add ((contDiffAt_deriv_of_two hf).differentiableAt (by simp))
    ((contDiffAt_deriv_of_two hg).differentiableAt (by simp))

private lemma iteratedDeriv_two_const_mul {c : ℝ} {f : ℝ → ℝ} :
    iteratedDeriv 2 (fun s => c * f s) 0 = c * iteratedDeriv 2 f 0 := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have h1 : deriv (fun s => c * f s) = fun s => c * deriv f s := by
    ext s; exact deriv_const_mul_field c
  rw [h1, deriv_const_mul_field]

private lemma iteratedDeriv_two_add_const {c : ℝ} {f : ℝ → ℝ} :
    iteratedDeriv 2 (fun s => f s + c) 0 = iteratedDeriv 2 f 0 := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have h1 : deriv (fun s => f s + c) = deriv f := by
    ext s; exact deriv_add_const c
  rw [h1]

private lemma norm_sq_add_smul_basis {n : ℕ} (x : Space n) (i : Fin n) (s : ℝ) :
    ‖x + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * x i * s + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j : Fin n,
      ‖(x + s • EuclideanSpace.basisFun (Fin n) ℝ i) j‖ ^ 2 =
        ‖x j‖ ^ 2 + if j = i then 2 * x i * s + s ^ 2 else 0 := by
    intro j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    by_cases hji : j = i
    · subst hji
      simp [EuclideanSpace.basisFun_apply]
      ring
    · simp [EuclideanSpace.basisFun_apply, hji]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private lemma lap_norm_sq {n : ℕ} (x : Space n) :
    lap (fun y : Space n => ‖y‖ ^ 2) x = 2 * (n : ℝ) := by
  unfold lap
  have hterm : ∀ i : Fin n,
      iteratedDeriv 2 (fun s : ℝ => ‖x + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2) 0 = 2 := by
    intro i
    simp_rw [norm_sq_add_smul_basis x i]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun s : ℝ => ‖x‖ ^ 2 + 2 * x i * s + s ^ 2) =
        fun s : ℝ => 2 * x i + 2 * s := by
      ext s
      have hd : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 + 2 * x i * s + s ^ 2) (2 * x i + 2 * s) s := by
        have h := ((hasDerivAt_const s (‖x‖ ^ 2)).fun_add
          ((hasDerivAt_id s).const_mul (2 * x i))).fun_add (hasDerivAt_pow 2 s)
        simpa [mul_one, zero_add] using h
      exact hd.deriv
    rw [h1]
    have hd2 : HasDerivAt (fun s : ℝ => 2 * x i + 2 * s) 2 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (2 * x i)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      simpa using h
    exact hd2.deriv
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma contDiffAt_of_slab {n : ℕ} {u : ℝ × Space n → ℝ}
    (hu : ContDiffOn ℝ ∞ u (slab n)) {t : ℝ} (ht : 0 < t) (x : Space n) :
    ContDiffAt ℝ ∞ u (t, x) := by
  have hopen : IsOpen {p : ℝ × Space n | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hsub : {p : ℝ × Space n | 0 < p.1} ⊆ slab n :=
    fun p hp => le_of_lt (show 0 < p.1 from hp)
  exact hu.contDiffAt (Filter.mem_of_superset (hopen.mem_nhds ht) hsub)

private lemma contDiffAt_slice_space {n : ℕ} {u : ℝ × Space n → ℝ}
    (hu : ContDiffOn ℝ ∞ u (slab n)) {t : ℝ} (ht : 0 < t) (x : Space n) (i : Fin n) :
    ContDiffAt ℝ 2 (fun s : ℝ => u (t, x + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 := by
  have h1 : ContDiffAt ℝ 2 u (t, x) :=
    (contDiffAt_of_slab hu ht x).of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 : ContDiffAt ℝ 2 (fun s : ℝ => (t, x + s • EuclideanSpace.basisFun (Fin n) ℝ i)) (0 : ℝ) := by
    fun_prop
  have heq : (t, x + (0 : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ i) = (t, x) := by simp
  rw [← heq] at h1
  exact h1.comp (0 : ℝ) h2

private lemma differentiableAt_slice_time {n : ℕ} {u : ℝ × Space n → ℝ}
    (hu : ContDiffOn ℝ ∞ u (slab n)) {t : ℝ} (ht : 0 < t) (x : Space n) :
    DifferentiableAt ℝ (fun s : ℝ => u (s, x)) t := by
  have h1 : ContDiffAt ℝ 1 u (t, x) :=
    (contDiffAt_of_slab hu ht x).of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 : ContDiffAt ℝ 1 (fun s : ℝ => (s, x)) t := by fun_prop
  exact (h1.comp t h2).differentiableAt (by simp)

end OMA_mo_327943_Proof

open OMA_mo_327943_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_327943.main := by
  intro n yPlus yMinus _ hyMinus u₁ u₂ hu₁ hu₂ hu₁0 hu₂0 T hT x₀
  by_contra hlt
  push_neg at hlt
  rcases hu₁ with ⟨hu₁_cd, ⟨B₁, hB₁_nn, hB₁⟩, hu₁_pde⟩
  rcases hu₂ with ⟨hu₂_cd, ⟨B₂, hB₂_nn, hB₂⟩, hu₂_pde⟩
  have hT_pos : 0 < T := by
    rcases eq_or_lt_of_le hT with rfl | hpos
    · rw [hu₁0 x₀, hu₂0 x₀] at hlt
      linarith [hyMinus.2.2 x₀]
    · exact hpos
  set B : ℝ := B₁ + B₂
  have hB_nn : 0 ≤ B := add_nonneg hB₁_nn hB₂_nn
  set K : ℝ := B + 1
  have hK_pos : 0 < K := by dsimp [K]; linarith
  -- Define w = u₁ - u₂ and z(t,x) = exp(-K*t)*w(t,x) + ε*(‖x‖² + 2*n*t)
  have hw_neg : u₁ (T, x₀) - u₂ (T, x₀) < 0 := sub_neg.mpr hlt
  set D : ℝ := ‖x₀‖ ^ 2 + 2 * (n : ℝ) * T + 1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set ε : ℝ := -(Real.exp (-K * T) * (u₁ (T, x₀) - u₂ (T, x₀))) / (2 * D)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hnum : 0 < -(Real.exp (-K * T) * (u₁ (T, x₀) - u₂ (T, x₀))) :=
      neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) hw_neg)
    positivity
  let z : ℝ × Space n → ℝ := fun p =>
    Real.exp (-K * p.1) * (u₁ p - u₂ p) + ε * (‖p.2‖ ^ 2 + 2 * (n : ℝ) * p.1)
  have hz_Tx₀ : z (T, x₀) < 0 := by
    dsimp [z, ε]
    have h1 : ‖x₀‖ ^ 2 + 2 * (n : ℝ) * T < D := by dsimp [D]; linarith
    have hnum : 0 < -(Real.exp (-K * T) * (u₁ (T, x₀) - u₂ (T, x₀))) :=
      neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) hw_neg)
    have h2 : -(Real.exp (-K * T) * (u₁ (T, x₀) - u₂ (T, x₀))) / (2 * D) *
        (‖x₀‖ ^ 2 + 2 * (n : ℝ) * T) <
        -(Real.exp (-K * T) * (u₁ (T, x₀) - u₂ (T, x₀))) / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- Choose radius R > ‖x₀‖ with ε * R^2 > B
  set R : ℝ := max (‖x₀‖ + 1) (Real.sqrt (B / ε) + 1)
  have hR_x₀ : ‖x₀‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_sq : B < ε * R ^ 2 := by
    have h1 : Real.sqrt (B / ε) + 1 ≤ R := le_max_right _ _
    have h2 : B / ε < (Real.sqrt (B / ε) + 1) ^ 2 := by
      have hnn : 0 ≤ B / ε := div_nonneg hB_nn hε_pos.le
      nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (B / ε)]
    have h3 : B / ε < R ^ 2 := lt_of_lt_of_le h2 (pow_le_pow_left₀ (by positivity) h1 2)
    exact (div_lt_iff₀' hε_pos).mp h3
  -- Compact cylinder S = [0, T] × closedBall 0 R
  let S : Set (ℝ × Space n) := Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Space n) R
  have hS_sub : S ⊆ slab n := fun p hp => hp.1.1
  have hS_compact : IsCompact S := isCompact_Icc.prod (isCompact_closedBall (0 : Space n) R)
  have hTx₀_mem : (T, x₀) ∈ S :=
    ⟨⟨hT_pos.le, le_refl T⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact hR_x₀.le⟩
  have hz_cont : ContinuousOn z S := by
    have h1 : ContinuousOn u₁ S := hu₁_cd.continuousOn.mono hS_sub
    have h2 : ContinuousOn u₂ S := hu₂_cd.continuousOn.mono hS_sub
    have h3 : ContinuousOn (fun p : ℝ × Space n => Real.exp (-K * p.1)) S := by fun_prop
    have h4 : ContinuousOn (fun p : ℝ × Space n => ε * (‖p.2‖ ^ 2 + 2 * (n : ℝ) * p.1)) S := by fun_prop
    exact (h3.mul (h1.sub h2)).add h4
  obtain ⟨⟨t₀, x₁⟩, hp_mem, hp_min⟩ := hS_compact.exists_isMinOn ⟨(T, x₀), hTx₀_mem⟩ hz_cont
  have hz_neg : z (t₀, x₁) < 0 := lt_of_le_of_lt (hp_min hTx₀_mem) hz_Tx₀
  -- Show 0 < t₀
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le hp_mem.1.1 with rfl | hpos
    · have hz0 : 0 ≤ z (0, x₁) := by
        dsimp [z]
        rw [hu₁0 x₁, hu₂0 x₁]
        have h1 : 0 ≤ yMinus x₁ := hyMinus.2.2 x₁
        have h2 : 0 ≤ ε * (‖x₁‖ ^ 2 + 2 * (n : ℝ) * 0) := by positivity
        simp only [mul_zero, Real.exp_zero, one_mul, sub_sub_cancel]
        linarith
      linarith
    · exact hpos
  -- Show ‖x₁‖ < R
  have hx₁_lt : ‖x₁‖ < R := by
    have hle : ‖x₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp_mem.2
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have hw_bd : -(B) ≤ u₁ (t₀, x₁) - u₂ (t₀, x₁) := by
        have h1 := (abs_le.mp (hB₁ t₀ ht₀_pos.le x₁)).1
        have h2 := (abs_le.mp (hB₂ t₀ ht₀_pos.le x₁)).2
        dsimp [B]; linarith
      have hexp_le : Real.exp (-K * t₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hz_pos : 0 < z (t₀, x₁) := by
        dsimp [z]
        have h1 : -B ≤ Real.exp (-K * t₀) * (u₁ (t₀, x₁) - u₂ (t₀, x₁)) := by
          have := mul_le_mul_of_nonneg_left hw_bd (Real.exp_pos (-K * t₀)).le
          nlinarith [Real.exp_pos (-K * t₀)]
        have h2 : ε * R ^ 2 ≤ ε * (‖x₁‖ ^ 2 + 2 * (n : ℝ) * t₀) := by
          rw [heq]
          have hnt : 0 ≤ 2 * (n : ℝ) * t₀ := by positivity
          nlinarith
        linarith
      linarith
    · exact hlt'
  -- Step 1: timeDerivative z t₀ x₁ ≤ 0
  have hdiff₁_t : DifferentiableAt ℝ (fun s => u₁ (s, x₁)) t₀ :=
    differentiableAt_slice_time hu₁_cd ht₀_pos x₁
  have hdiff₂_t : DifferentiableAt ℝ (fun s => u₂ (s, x₁)) t₀ :=
    differentiableAt_slice_time hu₂_cd ht₀_pos x₁
  have hzt_deriv : HasDerivAt (fun s => z (s, x₁))
      (Real.exp (-K * t₀) * (timeDerivative u₁ t₀ x₁ - timeDerivative u₂ t₀ x₁) -
       K * Real.exp (-K * t₀) * (u₁ (t₀, x₁) - u₂ (t₀, x₁)) + ε * (2 * (n : ℝ))) t₀ := by
    have hexp : HasDerivAt (fun s => Real.exp (-K * s)) (Real.exp (-K * t₀) * (-K)) t₀ := by
      have h1 : HasDerivAt (fun s => -K * s) (-K) t₀ := by
        simpa using (hasDerivAt_id t₀).const_mul (-K)
      exact h1.exp
    have hw_d : HasDerivAt (fun s => u₁ (s, x₁) - u₂ (s, x₁))
        (timeDerivative u₁ t₀ x₁ - timeDerivative u₂ t₀ x₁) t₀ :=
      hdiff₁_t.hasDerivAt.fun_sub hdiff₂_t.hasDerivAt
    have hprod := hexp.fun_mul hw_d
    have hlin : HasDerivAt (fun s => ε * (‖x₁‖ ^ 2 + 2 * (n : ℝ) * s)) (ε * (2 * (n : ℝ))) t₀ := by
      have h1 : HasDerivAt (fun s => ‖x₁‖ ^ 2 + 2 * (n : ℝ) * s) (2 * (n : ℝ)) t₀ := by
        have := (hasDerivAt_const t₀ (‖x₁‖ ^ 2)).fun_add ((hasDerivAt_id t₀).const_mul (2 * (n : ℝ)))
        simpa using this
      exact h1.const_mul ε
    have hsum := hprod.fun_add hlin
    have hval : Real.exp (-K * t₀) * -K * (u₁ (t₀, x₁) - u₂ (t₀, x₁)) +
        Real.exp (-K * t₀) * (timeDerivative u₁ t₀ x₁ - timeDerivative u₂ t₀ x₁) + ε * (2 * (n : ℝ)) =
        Real.exp (-K * t₀) * (timeDerivative u₁ t₀ x₁ - timeDerivative u₂ t₀ x₁) -
        K * Real.exp (-K * t₀) * (u₁ (t₀, x₁) - u₂ (t₀, x₁)) + ε * (2 * (n : ℝ)) := by ring
    rwa [hval] at hsum
  have hzt_nonpos : timeDerivative z t₀ x₁ ≤ 0 := by
    refine deriv_nonpos_of_isMinOn_Icc ht₀_pos hzt_deriv.differentiableAt fun t ht => ?_
    exact hp_min ⟨⟨ht.1, ht.2.trans hp_mem.1.2⟩, hp_mem.2⟩
  -- Step 2: lap (fun y => z (t₀, y)) x₁ ≥ 0
  have hlap_nonneg : 0 ≤ lap (fun y => z (t₀, y)) x₁ := by
    unfold lap
    refine Finset.sum_nonneg fun i _ => ?_
    have hcd1 := contDiffAt_slice_space hu₁_cd ht₀_pos x₁ i
    have hcd2 := contDiffAt_slice_space hu₂_cd ht₀_pos x₁ i
    have hcd_norm : ContDiffAt ℝ 2
        (fun s : ℝ => ‖x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2) 0 := by
      simp_rw [norm_sq_add_smul_basis x₁ i]; fun_prop
    have hcd_z : ContDiffAt ℝ 2
        (fun s : ℝ => z (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 := by
      dsimp [z]
      exact (contDiffAt_const.mul (hcd1.sub hcd2)).add (contDiffAt_const.mul (hcd_norm.add contDiffAt_const))
    have hloc_min : IsLocalMin (fun s : ℝ => z (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 := by
      have hδ : 0 < R - ‖x₁‖ := sub_pos.mpr hx₁_lt
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      have hmem : (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i) ∈ S := by
        refine ⟨hp_mem.1, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hnorm_e : ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ = 1 := by
          rw [EuclideanSpace.norm_eq]
          simp [EuclideanSpace.basisFun_apply]
        calc ‖x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i‖
            ≤ ‖x₁‖ + ‖s • EuclideanSpace.basisFun (Fin n) ℝ i‖ := norm_add_le _ _
          _ = ‖x₁‖ + |s| * 1 := by rw [norm_smul, Real.norm_eq_abs, hnorm_e]
          _ ≤ R := by linarith
      simpa using hp_min hmem
    exact iteratedDeriv_two_nonneg_of_isLocalMin hcd_z hloc_min
  -- Step 3: Compute lap z at (t₀, x₁)
  have hlap_z : lap (fun y => z (t₀, y)) x₁ =
      Real.exp (-K * t₀) * (lap (fun y => u₁ (t₀, y)) x₁ - lap (fun y => u₂ (t₀, y)) x₁) +
      ε * (2 * (n : ℝ)) := by
    have hterm : ∀ i : Fin n,
        iteratedDeriv 2 (fun s : ℝ => z (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 =
        Real.exp (-K * t₀) *
          (iteratedDeriv 2 (fun s : ℝ => u₁ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 -
           iteratedDeriv 2 (fun s : ℝ => u₂ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0) +
        ε * iteratedDeriv 2 (fun s : ℝ => ‖x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2) 0 := by
      intro i
      have hcd1 := contDiffAt_slice_space hu₁_cd ht₀_pos x₁ i
      have hcd2 := contDiffAt_slice_space hu₂_cd ht₀_pos x₁ i
      have hcd_norm : ContDiffAt ℝ 2
          (fun s : ℝ => ‖x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2) 0 := by
        simp_rw [norm_sq_add_smul_basis x₁ i]; fun_prop
      have hcd_left : ContDiffAt ℝ 2
          (fun s : ℝ => Real.exp (-K * t₀) * (u₁ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i) -
            u₂ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i))) 0 :=
        contDiffAt_const.mul (hcd1.sub hcd2)
      have hcd_right : ContDiffAt ℝ 2
          (fun s : ℝ => ε * (‖x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2 + 2 * (n : ℝ) * t₀)) 0 :=
        contDiffAt_const.mul (hcd_norm.add contDiffAt_const)
      dsimp [z]
      rw [iteratedDeriv_two_add hcd_left hcd_right,
          iteratedDeriv_two_const_mul, iteratedDeriv_two_const_mul,
          iteratedDeriv_two_add_const]
      have hsub : iteratedDeriv 2
          (fun s : ℝ => u₁ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i) -
                        u₂ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 =
          iteratedDeriv 2 (fun s : ℝ => u₁ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 -
          iteratedDeriv 2 (fun s : ℝ => u₂ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 := by
        have hneg : (fun s : ℝ => u₁ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i) -
                                  u₂ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i)) =
            fun s : ℝ => u₁ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i) +
                         (-1) * u₂ (t₀, x₁ + s • EuclideanSpace.basisFun (Fin n) ℝ i) := by
          ext s; ring
        rw [hneg, iteratedDeriv_two_add hcd1 (contDiffAt_const.mul hcd2),
            iteratedDeriv_two_const_mul]
        ring
      rw [hsub]
    unfold lap
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    exact congr_arg (ε * ·) (lap_norm_sq x₁)
  -- Step 4: Combine PDE at (t₀, x₁) to reach contradiction
  have hpde₁ := hu₁_pde t₀ ht₀_pos x₁
  have hpde₂ := hu₂_pde t₀ ht₀_pos x₁
  have hsq_diff : |u₁ (t₀, x₁)| ^ 2 - |u₂ (t₀, x₁)| ^ 2 =
      (u₁ (t₀, x₁) + u₂ (t₀, x₁)) * (u₁ (t₀, x₁) - u₂ (t₀, x₁)) := by
    rw [sq_abs, sq_abs]; ring
  set c : ℝ := u₁ (t₀, x₁) + u₂ (t₀, x₁)
  have hcK : 1 ≤ c + K := by
    have h1 := (abs_le.mp (hB₁ t₀ ht₀_pos.le x₁)).1
    have h2 := (abs_le.mp (hB₂ t₀ ht₀_pos.le x₁)).1
    dsimp [c, K, B]; linarith
  have hcomb : timeDerivative z t₀ x₁ - lap (fun y => z (t₀, y)) x₁ + (c + K) * z (t₀, x₁) =
      (c + K) * (ε * (‖x₁‖ ^ 2 + 2 * (n : ℝ) * t₀)) := by
    rw [show timeDerivative z t₀ x₁ =
        Real.exp (-K * t₀) * (timeDerivative u₁ t₀ x₁ - timeDerivative u₂ t₀ x₁) -
        K * Real.exp (-K * t₀) * (u₁ (t₀, x₁) - u₂ (t₀, x₁)) + ε * (2 * (n : ℝ)) from hzt_deriv.deriv]
    rw [hlap_z, hpde₁, hpde₂]
    dsimp [z, c]
    have : |u₁ (t₀, x₁)| ^ 2 - |u₂ (t₀, x₁)| ^ 2 =
        (u₁ (t₀, x₁) + u₂ (t₀, x₁)) * (u₁ (t₀, x₁) - u₂ (t₀, x₁)) := hsq_diff
    rw [sq_abs, sq_abs]
    ring
  have hrhs_nn : 0 ≤ (c + K) * (ε * (‖x₁‖ ^ 2 + 2 * (n : ℝ) * t₀)) := by
    have : 0 ≤ ε * (‖x₁‖ ^ 2 + 2 * (n : ℝ) * t₀) := by positivity
    nlinarith
  have hlhs_neg : timeDerivative z t₀ x₁ - lap (fun y => z (t₀, y)) x₁ + (c + K) * z (t₀, x₁) < 0 := by
    nlinarith [hzt_nonpos, hlap_nonneg, hcK, hz_neg]
  linarith
