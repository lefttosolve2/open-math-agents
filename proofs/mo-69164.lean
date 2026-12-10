import OMAStatements.S_mo_69164

open OMA.S_mo_69164
open Filter Topology

lemma it_two (f : ℝ → ℝ) : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma sd_nonpos {ψ : ℝ → ℝ} (h : ContDiff ℝ 2 ψ) (hmax : ∀ t, ψ t ≤ ψ 0) :
    iteratedDeriv 2 ψ 0 ≤ 0 := by
  have hd1 : deriv ψ 0 = 0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax)
  have h' : ContDiff ℝ (1 + 1) ψ := by convert h using 2; norm_num
  have hdd : Differentiable ℝ (deriv ψ) := by
    have := (contDiff_succ_iff_deriv.mp h').2.2
    exact this.differentiable (by norm_num)
  by_contra hpos
  push Not at hpos
  have hpos' : deriv (deriv ψ) 0 > 0 := by
    rwa [it_two] at hpos
  have ev := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := deriv ψ) hpos' hd1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ev
  have hmono : StrictMonoOn ψ (Set.Icc 0 (δ / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) h.continuous.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have := hball hdist
    have hx0 : (0:ℝ) < x - 0 := by linarith [hx.1]
    rw [sign_pos hx0] at this
    exact (sign_eq_one_iff.mp this)
  have := hmono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    (by linarith)
  linarith [hmax (δ / 2)]

lemma sd_perturb {U : ℝ → ℝ} (h : ContDiff ℝ 2 U) (a c ε : ℝ)
    (hmax : ∀ t, U t - ε * (c + 2 * a * t + t ^ 2) ≤ U 0 - ε * c) :
    iteratedDeriv 2 U 0 ≤ 2 * ε := by
  have hψ : ContDiff ℝ 2 (fun t => U t - ε * (c + 2 * a * t + t ^ 2)) := by
    apply h.sub
    exact contDiff_const.mul (by fun_prop)
  have key := sd_nonpos hψ (by intro t; simpa using hmax t)
  have h' : ContDiff ℝ (1 + 1) U := by convert h using 2; norm_num
  have hdd : Differentiable ℝ (deriv U) := by
    have := (contDiff_succ_iff_deriv.mp h').2.2
    exact this.differentiable (by norm_num)
  have hd : Differentiable ℝ U := h.differentiable (by norm_num)
  have h1 : deriv (fun t => U t - ε * (c + 2 * a * t + t ^ 2))
      = fun t => deriv U t - ε * (2 * a + 2 * t) := by
    ext t
    have h2 : HasDerivAt (fun t : ℝ => ε * (c + 2 * a * t + t ^ 2)) (ε * (2 * a + 2 * t)) t := by
      have := (((hasDerivAt_id t).const_mul (2 * a)).const_add c).add (hasDerivAt_pow 2 t)
      have h3 := this.const_mul ε
      refine HasDerivAt.congr_deriv h3 ?_
      simp only [Nat.cast_ofNat]
      ring
    exact ((hd t).hasDerivAt.sub h2).deriv
  have h4 : iteratedDeriv 2 (fun t => U t - ε * (c + 2 * a * t + t ^ 2)) 0
      = iteratedDeriv 2 U 0 - 2 * ε := by
    rw [it_two, it_two, h1]
    have h2 : HasDerivAt (fun t : ℝ => ε * (2 * a + 2 * t)) (ε * 2) 0 := by
      have := (((hasDerivAt_id (0:ℝ)).const_mul 2).const_add (2 * a)).const_mul ε
      simpa using this
    have h5 : deriv (fun t => deriv U t - ε * (2 * a + 2 * t)) 0
        = deriv (deriv U) 0 - ε * 2 := ((hdd 0).hasDerivAt.sub h2).deriv
    rw [h5]; ring
  linarith

lemma sumsq {n : ℕ} (φ : Fin n → ℝ → ℝ) (h : ∀ i, ContDiff ℝ 2 (φ i)) :
    2 * ∑ i, φ i 0 * iteratedDeriv 2 (φ i) 0 ≤ iteratedDeriv 2 (fun t => ∑ i, φ i t ^ 2) 0 := by
  have hd : ∀ i, Differentiable ℝ (φ i) := fun i => (h i).differentiable (by norm_num)
  have hdd : ∀ i, Differentiable ℝ (deriv (φ i)) := by
    intro i
    have h' : ContDiff ℝ (1 + 1) (φ i) := by convert h i using 2; norm_num
    have := (contDiff_succ_iff_deriv.mp h').2.2
    exact this.differentiable (by norm_num)
  have h1 : deriv (fun t => ∑ i, φ i t ^ 2) = fun t => ∑ i, 2 * φ i t * deriv (φ i) t := by
    ext t
    have : HasDerivAt (fun t => ∑ i, φ i t ^ 2) (∑ i, 2 * φ i t * deriv (φ i) t) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have := (hd i t).hasDerivAt.pow 2
      refine HasDerivAt.congr_deriv this ?_
      simp
    exact this.deriv
  rw [it_two, h1]
  have h2 : HasDerivAt (fun t => ∑ i, 2 * φ i t * deriv (φ i) t)
      (∑ i, (2 * deriv (φ i) 0 * deriv (φ i) 0 + 2 * φ i 0 * deriv (deriv (φ i)) 0)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have := (((hd i 0).hasDerivAt.const_mul 2).mul (hdd i 0).hasDerivAt)
    refine HasDerivAt.congr_deriv this ?_
    ring
  rw [h2.deriv, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [it_two]
  nlinarith [sq_nonneg (deriv (φ i) 0)]

lemma norm_line {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    ‖x + t • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x j + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul]
  simp [EuclideanSpace.inner_single_right]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_69164.main := by
  intro n d g hg hrange hpde
  set e : Fin d → EuclideanSpace ℝ (Fin d) := fun j => EuclideanSpace.single j (1 : ℝ) with he
  have hline : ∀ (x : EuclideanSpace ℝ (Fin d)) j i,
      ContDiff ℝ 2 (fun t : ℝ => g i (x + t • e j)) := fun x j i =>
    (hg i).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∑ i, g i x ^ 2 with hu
  have hucont : Continuous u := by
    apply continuous_finsetSum
    intro i _
    exact ((hg i).continuous).pow 2
  have hP : ∀ x j, 2 * ∑ i, g i x * iteratedDeriv 2 (fun t : ℝ => g i (x + t • e j)) 0
      ≤ iteratedDeriv 2 (fun t : ℝ => u (x + t • e j)) 0 := by
    intro x j
    have := sumsq (fun i t => g i (x + t • e j)) (hline x j)
    simpa using this
  have hQ : ∀ x, 2 * u x ≤ ∑ j, iteratedDeriv 2 (fun t : ℝ => u (x + t • e j)) 0 := by
    intro x
    have h1 : 2 * u x = ∑ j, 2 * ∑ i, g i x * iteratedDeriv 2 (fun t : ℝ => g i (x + t • e j)) 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have := hpde x
      unfold lap at this
      simp only [Finset.mul_sum] at this
      rw [this]
    rw [h1]
    exact Finset.sum_le_sum (fun j _ => hP x j)
  have hR : ∀ ε : ℝ, 0 < ε → ∀ x, u x ≤ ε * (d + ‖x‖ ^ 2) := by
    intro ε hε x
    set w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u x - ε * ‖x‖ ^ 2 with hw
    have hwc : Continuous w := hucont.sub (continuous_const.mul (continuous_norm.pow 2))
    have hub : ∀ y, u y ≤ n := by
      intro y
      calc u y ≤ ∑ _i : Fin n, (1:ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            have := hrange i y
            nlinarith [this.1, this.2]
        _ = n := by simp
    have htend : Tendsto w (cocompact _) atBot := by
      have h1 : Tendsto (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖) (cocompact _) atTop :=
        tendsto_norm_cocompact_atTop
      have h2 : Tendsto (fun y : EuclideanSpace ℝ (Fin d) => (n:ℝ) - ε * ‖y‖ ^ 2) (cocompact _) atBot := by
        have h3 := ((tendsto_pow_atTop (two_ne_zero)).comp h1).const_mul_atTop hε
        have h4 := tendsto_atBot_add_const_left _ (n:ℝ) (tendsto_neg_atBot_iff.mpr h3)
        refine h4.congr ?_
        intro y; simp [sub_eq_add_neg]
      refine tendsto_atBot_mono (fun y => ?_) h2
      simp only [hw]
      linarith [hub y]
    obtain ⟨x0, hx0⟩ := hwc.exists_forall_ge htend
    have hj : ∀ j, iteratedDeriv 2 (fun t : ℝ => u (x0 + t • e j)) 0 ≤ 2 * ε := by
      intro j
      have hsm : ContDiff ℝ 2 (fun t : ℝ => u (x0 + t • e j)) := by
        simp only [hu]
        apply ContDiff.sum
        intro i _
        exact (hline x0 j i).pow 2
      apply sd_perturb hsm (x0 j) (‖x0‖ ^ 2) ε
      intro t
      have h6 := hx0 (x0 + t • e j)
      simp only [hw] at h6
      have hn : ‖x0 + t • e j‖ ^ 2 = ‖x0‖ ^ 2 + 2 * t * x0 j + t ^ 2 := norm_line x0 j t
      rw [hn] at h6
      show u (x0 + t • e j) - ε * (‖x0‖ ^ 2 + 2 * (x0 j) * t + t ^ 2)
        ≤ u (x0 + (0:ℝ) • e j) - ε * ‖x0‖ ^ 2
      simp only [zero_smul, add_zero]
      linarith
    have h2 : 2 * u x0 ≤ 2 * (d * ε) := by
      calc 2 * u x0 ≤ ∑ j, iteratedDeriv 2 (fun t : ℝ => u (x0 + t • e j)) 0 := hQ x0
        _ ≤ ∑ _j : Fin d, 2 * ε := Finset.sum_le_sum (fun j _ => hj j)
        _ = 2 * (d * ε) := by simp; ring
    have h3 := hx0 x
    simp only [hw] at h3
    nlinarith [sq_nonneg ‖x0‖, mul_nonneg hε.le (sq_nonneg ‖x0‖), sq_nonneg ‖x‖]
  have hu0 : ∀ x, u x ≤ 0 := by
    intro x
    by_contra hpos
    push Not at hpos
    set K : ℝ := d + ‖x‖ ^ 2 + 1 with hK
    have hKpos : 0 < K := by positivity
    have := hR (u x / (2 * K)) (by positivity) x
    have h5 : u x / (2 * K) * (d + ‖x‖ ^ 2) ≤ u x / (2 * K) * K := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : u x / (2 * K) * K = u x / 2 := by field_simp
    linarith
  intro i x
  have : g i x ^ 2 ≤ u x := Finset.single_le_sum (f := fun i => g i x ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have h0 : g i x ^ 2 ≤ 0 := le_trans this (hu0 x)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h0 (sq_nonneg _))
