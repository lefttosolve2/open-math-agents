import OMAStatements.S_mo_327943

namespace HeatComparison

open OMA.S_mo_327943 Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

lemma smooth_at {n : ℕ} {f : ℝ × Space n → ℝ} (hf : ContDiffOn ℝ ∞ f (slab n))
    {t : ℝ} (ht : 0 < t) (x : Space n) : ContDiffAt ℝ ∞ f (t, x) := by
  have hs : slab n ∈ 𝓝 (t, x) := by
    have hpositive : (fun p : ℝ × Space n => p.1) ⁻¹' Ioi 0 ∈ 𝓝 (t, x) :=
      continuous_fst.continuousAt (Ioi_mem_nhds ht)
    refine mem_of_superset hpositive (fun p hp => ?_)
    change 0 < p.1 at hp
    exact hp.le
  exact (hf (t, x) ht.le).contDiffAt hs

lemma smooth_time {n : ℕ} {f : ℝ × Space n → ℝ} {t : ℝ} {x : Space n}
    (hf : ContDiffAt ℝ ∞ f (t, x)) : ContDiffAt ℝ ∞ (fun s : ℝ => f (s, x)) t :=
  hf.comp t (by fun_prop)

lemma smooth_space {n : ℕ} {f : ℝ × Space n → ℝ} {t : ℝ} {x : Space n}
    (hf : ContDiffAt ℝ ∞ f (t, x)) : ContDiffAt ℝ ∞ (fun y : Space n => f (t, y)) x :=
  hf.comp x (by fun_prop)

lemma smooth_line {n : ℕ} {f : Space n → ℝ} {x : Space n} (v : Space n)
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun s : ℝ => f (x + s • v)) 0 := by
  have hinner : ContDiffAt ℝ 2 (fun s : ℝ => x + s • v) 0 := by fun_prop
  have houter : ContDiffAt ℝ 2 f ((fun s : ℝ => x + s • v) 0) := by simpa using hf
  exact houter.comp 0 hinner

lemma lap_add {n : ℕ} {f g : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    lap (fun z => f z + g z) x = lap f x + lap g x := by
  unfold lap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedDeriv_add (smooth_line _ hf) (smooth_line _ hg)

lemma lap_sub {n : ℕ} {f g : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    lap (fun z => f z - g z) x = lap f x - lap g x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedDeriv_sub (smooth_line _ hf) (smooth_line _ hg)

lemma lap_const_mul {n : ℕ} (c : ℝ) (f : Space n → ℝ) (x : Space n) :
    lap (fun z => c * f z) x = c * lap f x := by
  unfold lap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedDeriv_const_mul_field c _

lemma second_derivative_nonneg {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hm : IsLocalMin f 0) : 0 ≤ iteratedDeriv 2 f 0 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hf' : DifferentiableAt ℝ (deriv f) 0 :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  by_contra! hneg
  have hlim := hf'.hasDerivAt.tendsto_slope_zero_right
  have hneg' := hlim.eventually (Iio_mem_nhds hneg)
  have hmin' : ∀ᶠ s : ℝ in 𝓝[>] 0, f 0 ≤ f s := nhdsWithin_le_nhds hm
  have hd' : ∀ᶠ s : ℝ in 𝓝[>] 0, DifferentiableAt ℝ f s :=
    nhdsWithin_le_nhds ((hf.eventually (by norm_num)).mono fun s hs => hs.differentiableAt (by norm_num))
  obtain ⟨δ, hδ, hsmall⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (hneg'.and (hmin'.and hd'))
  have hr : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have hd : ∀ s ∈ Ioo (0 : ℝ) (δ/2), DifferentiableAt ℝ f s :=
    fun s hs => (hsmall ⟨hs.1, hs.2.trans hr.2⟩).2.2
  have hc : ContinuousOn f (Icc (0 : ℝ) (δ / 2)) := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst s
      exact hf.continuousAt.continuousWithinAt
    · exact (hsmall ⟨h, hs.2.trans_lt hr.2⟩).2.2.continuousAt.continuousWithinAt
  obtain ⟨z, hz, hzeq⟩ := exists_deriv_eq_slope f hr.1 hc (fun s hs => (hd s hs).differentiableWithinAt)
  have hzneg := (hsmall ⟨hz.1, hz.2.trans hr.2⟩).1
  have hderiv0 := hm.deriv_eq_zero
  have hfz : deriv f z < 0 := by
    have hdiv : deriv f z / z < 0 := by
      simpa only [smul_eq_mul, zero_add, hderiv0, sub_zero, div_eq_mul_inv, mul_comm] using hzneg
    by_contra! hn
    exact hdiv.not_ge (div_nonneg hn hz.1.le)
  exact hfz.not_ge (hzeq ▸ div_nonneg (sub_nonneg.mpr (hsmall hr).2.1)
    (sub_nonneg.mpr hr.1.le))

lemma lap_nonneg_at_min {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMin f x) : 0 ≤ lap f x := by
  apply Finset.sum_nonneg
  intro i _
  apply second_derivative_nonneg (smooth_line _ hf)
  have hc : ContinuousAt (fun s : ℝ => x + s • EuclideanSpace.basisFun (Fin n) ℝ i) 0 := by
    fun_prop
  have hlim : Tendsto (fun s : ℝ => x + s • EuclideanSpace.basisFun (Fin n) ℝ i)
      (𝓝 0) (𝓝 x) := by
    rw [ContinuousAt] at hc
    rwa [zero_smul, add_zero] at hc
  have hh : ∀ᶠ s : ℝ in 𝓝 0, f x ≤ f (x + s • EuclideanSpace.basisFun (Fin n) ℝ i) :=
    hlim.eventually hm
  change ∀ᶠ s : ℝ in 𝓝 0, f (x + (0 : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ i) ≤
    f (x + s • EuclideanSpace.basisFun (Fin n) ℝ i)
  rwa [zero_smul, add_zero]

lemma second_derivative_quadratic (a c : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => c + (a * s + s ^ 2)) 0 = 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h' : deriv (fun s : ℝ => c + (a * s + s ^ 2)) = fun s => a + 2 * s := by
    funext s
    simpa using
      ((((hasDerivAt_id s).const_mul a).add ((hasDerivAt_id s).pow 2)).const_add c).deriv
  rw [h']
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add a).deriv

lemma lap_quadratic {n : ℕ} (c : ℝ) (x : Space n) :
    lap (fun z => c + ‖z‖^2) x = 2 * n := by
  unfold lap
  have hquad (i : Fin n) :
      (fun s : ℝ => c + ‖x + s • EuclideanSpace.basisFun (Fin n) ℝ i‖^2) =
      (fun s : ℝ => (c + ‖x‖^2) + ((2 * x i) * s + s^2)) := by
    funext s
    rw [norm_add_sq_real, inner_smul_right, EuclideanSpace.inner_basisFun_real,
      norm_smul, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  calc
    _ = ∑ _ : Fin n, (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hquad]
      exact second_derivative_quadratic (2 * x i) (c + ‖x‖^2)
    _ = _ := by simp [mul_comm]

lemma time_derivative_nonpos {f : ℝ → ℝ} {t T : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hf : DifferentiableAt ℝ f t) (hm : IsMinOn f (Icc 0 T) t) : deriv f t ≤ 0 := by
  apply le_of_tendsto hf.hasDerivAt.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (show -t < 0 by linarith)] with s hs
  change s⁻¹ * (f (t + s) - f t) ≤ 0
  refine mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hs.2.le) (sub_nonneg.mpr (isMinOn_iff.mp hm _ ?_))
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

end HeatComparison

namespace HeatComparison

open OMA.S_mo_327943 Set Filter Metric
open scoped ContDiff Topology

set_option maxHeartbeats 1000000 in
lemma weak_maximum {n : ℕ} {w c : ℝ × Space n → ℝ}
    (hw : ContDiffOn ℝ ∞ w (slab n))
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x, -B ≤ w (t, x))
    (hc : ∀ t > 0, ∀ x, 0 ≤ c (t, x))
    (hpde : ∀ t > 0, ∀ x,
      timeDerivative w t x - lap (fun z => w (t, z)) x = -c (t, x) * w (t, x))
    (hzero : ∀ x, 0 ≤ w (0, x)) :
    ∀ t ≥ 0, ∀ x, 0 ≤ w (t, x) := by
  intro T hT x
  by_contra! hx
  obtain ⟨B, hB, hbound⟩ := hbound
  let A : ℝ := 2 * (n : ℝ) + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let barrier : ℝ × Space n → ℝ := fun p => 1 + A * p.1 + ‖p.2‖ ^ 2
  have hb (t : ℝ) (ht : 0 ≤ t) (z : Space n) : 0 < barrier (t, z) := by
    dsimp [barrier]
    positivity
  let ε := -w (T, x) / (2 * barrier (T, x))
  have hε : 0 < ε := div_pos (neg_pos.mpr hx) (mul_pos (by norm_num) (hb T hT x))
  let g : ℝ × Space n → ℝ := fun p => w p + ε * barrier p
  have hgx : g (T, x) < 0 := by
    have hcalc : ε * barrier (T, x) = -w (T, x) / 2 := by
      dsimp [ε]
      field_simp [(hb T hT x).ne']
    change w (T, x) + ε * barrier (T, x) < 0
    rw [hcalc]
    linarith
  let R := ‖x‖ + 1 + (B + 1) / ε
  have hR : ‖x‖ < R := by dsimp [R]; linarith [div_pos (by linarith : 0 < B+1) hε]
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x, div_nonneg (by linarith : 0 ≤ B+1) hε.le]
  have hRB : B < ε * R ^ 2 := by
    have hεR : ε * R = ε * (‖x‖ + 1) + (B + 1) := by
      dsimp [R]
      field_simp [hε.ne']
    have hle : R ≤ R ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ R by linarith) (show 0 ≤ R-1 by linarith)]
    have hpos : 0 ≤ ε * (‖x‖ + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left hle hε.le]
  let K := Icc 0 T ×ˢ Metric.closedBall (0 : Space n) R
  have hxK : (T, x) ∈ K := ⟨⟨hT, le_rfl⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hR.le⟩
  have hsubset : K ⊆ slab n := fun p hp => hp.1.1
  have hcompact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hbarCont : Continuous barrier := by
    dsimp [barrier]
    fun_prop
  have hgc : ContinuousOn g K :=
    (hw.continuousOn.mono hsubset).add ((continuous_const.mul hbarCont).continuousOn)
  obtain ⟨p, hp, hpmin⟩ := hcompact.exists_isMinOn ⟨(T, x), hxK⟩ hgc
  have hmin := isMinOn_iff.mp hpmin
  have hpneg := (hmin _ hxK).trans_lt hgx
  have hpt : p.1 ∈ Icc 0 T := hp.1
  have hpbound : ‖p.2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
  have hptpos : 0 < p.1 := by
    by_contra! hf
    have heq : p.1 = 0 := le_antisymm hf hpt.1
    have hn : 0 ≤ g p := by
      change 0 ≤ w (p.1, p.2) + ε * barrier (p.1, p.2)
      rw [heq]
      exact add_nonneg (hzero _) (mul_nonneg hε.le (hb 0 le_rfl _).le)
    exact hpneg.not_ge hn
  have hpinterior : ‖p.2‖ < R := by
    by_contra! hf
    have heq := le_antisymm hpbound hf
    have hsmall : ε * ‖p.2‖ ^ 2 ≤ ε * barrier (p.1, p.2) := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      dsimp [barrier]
      linarith [mul_nonneg hA hpt.1]
    change w (p.1, p.2) + ε * barrier (p.1, p.2) < 0 at hpneg
    rw [heq] at hsmall
    linarith [hbound p.1 hpt.1 p.2]
  have hws := smooth_at hw hptpos p.2
  have hsp : ContDiffAt ℝ 2 (fun z => w (p.1, z)) p.2 := (smooth_space hws).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hbsp : ContDiffAt ℝ 2 (fun z => barrier (p.1, z)) p.2 := by
    change ContDiffAt ℝ 2 (fun z : Space n => (1 + A * p.1) + ‖z‖ ^ 2) p.2
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt
  have hgsp : ContDiffAt ℝ 2 (fun z => g (p.1, z)) p.2 :=
    hsp.add (contDiffAt_const.mul hbsp)
  have hminsp : IsLocalMin (fun z => g (p.1, z)) p.2 := by
    have hball : p.2 ∈ Metric.ball (0 : Space n) R := by simpa [Metric.mem_ball, dist_zero_right] using hpinterior
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
    exact hmin _ (show (p.1, z) ∈ K from ⟨hpt, Metric.ball_subset_closedBall hz⟩)
  have hlap := lap_nonneg_at_min hgsp hminsp
  have hglap : lap (fun z => g (p.1, z)) p.2 =
      lap (fun z => w (p.1, z)) p.2 + ε * (2 * n) := by
    change lap (fun z => w (p.1, z) + ε * barrier (p.1, z)) p.2 = _
    rw [lap_add hsp (contDiffAt_const.mul hbsp), lap_const_mul]
    have hB := lap_quadratic (1 + A * p.1) p.2
    change lap (fun z => barrier (p.1, z)) p.2 = _ at hB
    rw [hB]
  have hminT : IsMinOn (fun s => g (s, p.2)) (Icc 0 T) p.1 :=
    fun s hs => hmin _ (show (s, p.2) ∈ K from ⟨hs, hp.2⟩)
  have hwtime := (smooth_time hws).differentiableAt (by simp)
  have hbtime : HasDerivAt (fun s : ℝ => barrier (s, p.2)) A p.1 := by
    unfold barrier
    simpa using (((hasDerivAt_id p.1).const_mul A).const_add 1).add_const (‖p.2‖ ^ 2)
  have hgtime : HasDerivAt (fun s => g (s, p.2))
      (timeDerivative w p.1 p.2 + ε * A) p.1 :=
    hwtime.hasDerivAt.add (hbtime.const_mul ε)
  have hgt := time_derivative_nonpos hptpos hpt.2 hgtime.differentiableAt hminT
  have hgd : deriv (fun s => g (s, p.2)) p.1 = timeDerivative w p.1 p.2 + ε * A :=
    hgtime.deriv
  have hwp : w (p.1, p.2) < 0 := by
    change w (p.1, p.2) + ε * barrier (p.1, p.2) < 0 at hpneg
    linarith [mul_pos hε (hb p.1 hpt.1 p.2)]
  have hineq : 0 ≤ timeDerivative w p.1 p.2 - lap (fun z => w (p.1, z)) p.2 := by
    rw [hpde p.1 hptpos p.2]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hc p.1 hptpos p.2)) hwp.le
  rw [hglap] at hlap
  rw [hgd] at hgt
  dsimp [A] at hgt
  linarith

end HeatComparison

open OMA.S_mo_327943 HeatComparison
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_327943.main := by
  intro n yPlus yMinus _ hym u₁ u₂ hu₁ hu₂ hy₁ hy₂ t ht z
  obtain ⟨hs₁, ⟨B₁, hB₁, hb₁⟩, hp₁⟩ := hu₁
  obtain ⟨hs₂, ⟨B₂, hB₂, hb₂⟩, hp₂⟩ := hu₂
  let K := B₁ + B₂
  have hK : 0 ≤ K := add_nonneg hB₁ hB₂
  let v : ℝ × Space n → ℝ := fun p => u₁ p - u₂ p
  let w : ℝ × Space n → ℝ := fun p => Real.exp (-K * p.1) * v p
  let c : ℝ × Space n → ℝ := fun p => K + u₁ p + u₂ p
  have hv : ContDiffOn ℝ ∞ v (slab n) := hs₁.sub hs₂
  have hfactor : ContDiff ℝ ∞ (fun p : ℝ × Space n => Real.exp (-K * p.1)) := by
    fun_prop
  have hw : ContDiffOn ℝ ∞ w (slab n) := hfactor.contDiffOn.mul hv
  have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≥ 0, ∀ x, -B ≤ w (s, x) := by
    refine ⟨K, hK, fun s hs x => ?_⟩
    have hvabs : |v (s, x)| ≤ K := (abs_sub _ _).trans (add_le_add (hb₁ s hs x) (hb₂ s hs x))
    have he : Real.exp (-K * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) hs)
    have habs : |w (s, x)| ≤ K := by
      change |Real.exp (-K * s) * v (s, x)| ≤ K
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [mul_le_mul he hvabs (abs_nonneg _) zero_le_one]
    exact (abs_le.mp habs).1
  have hc : ∀ s > 0, ∀ x, 0 ≤ c (s, x) := by
    intro s hs x
    have h₁ := (abs_le.mp (hb₁ s hs.le x)).1
    have h₂ := (abs_le.mp (hb₂ s hs.le x)).1
    dsimp [c, K]
    linarith
  have hzero : ∀ x, 0 ≤ w (0, x) := by
    intro x
    simp [w, v, hy₁ x, hy₂ x, hym.2.2 x]
  have hpde : ∀ s > 0, ∀ x,
      timeDerivative w s x - lap (fun y => w (s, y)) x = -c (s, x) * w (s, x) := by
    intro s hs x
    have h₁ := smooth_at hs₁ hs x
    have h₂ := smooth_at hs₂ hs x
    have ht₁ := (smooth_time h₁).differentiableAt (by simp)
    have ht₂ := (smooth_time h₂).differentiableAt (by simp)
    have hs₁' := (smooth_space h₁).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
    have hs₂' := (smooth_space h₂).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
    have hvtime : HasDerivAt (fun t : ℝ => v (t, x))
        (timeDerivative u₁ s x - timeDerivative u₂ s x) s :=
      ht₁.hasDerivAt.sub ht₂.hasDerivAt
    have he : HasDerivAt (fun t : ℝ => Real.exp (-K * t)) (Real.exp (-K * s) * (-K)) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (-K)).exp
    have hwd : deriv (fun t : ℝ => Real.exp (-K * t) * v (t, x)) s =
        Real.exp (-K * s) * (-K) * v (s, x) +
          Real.exp (-K * s) * (timeDerivative u₁ s x - timeDerivative u₂ s x) :=
      (he.mul hvtime).deriv
    have hwl : lap (fun y => w (s, y)) x = Real.exp (-K * s) *
        (lap (fun y => u₁ (s, y)) x - lap (fun y => u₂ (s, y)) x) := by
      change lap (fun y => Real.exp (-K * s) * (u₁ (s, y) - u₂ (s, y))) x = _
      rw [lap_const_mul, lap_sub hs₁' hs₂']
    change deriv (fun t : ℝ => Real.exp (-K * t) * v (t, x)) s - _ = _
    rw [hwd, hwl, hp₁ s hs x, hp₂ s hs x, sq_abs, sq_abs]
    dsimp [c, w, v, id]
    ring
  have h := weak_maximum hw hbound hc hpde hzero t ht z
  change 0 ≤ Real.exp (-K * t) * (u₁ (t, z) - u₂ (t, z)) at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (Real.exp_pos _))
