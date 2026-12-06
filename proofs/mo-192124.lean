import OMAStatements.S_mo_192124

open Complex Set Filter Topology

namespace OMA.S_mo_192124

lemma zeta_ext {c : ℝ} (hc : c < 0) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {s | c < s.re ∧ s ≠ 1})
    (hre : ∀ s : ℂ, 1 < s.re → G s = riemannZeta s) :
    ∀ s : ℂ, c < s.re → s ≠ 1 → G s = riemannZeta s := by
  intro s hs hs1
  by_cases h1 : 1 < s.re
  · exact hre s h1
  set D : Set ℂ := {s | c < s.re} ∩ {s | s.im = 0 ∧ 1 ≤ s.re}ᶜ with hD
  have hDo : IsOpen D := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const Complex.continuous_re
    · apply isOpen_compl_iff.2
      exact ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re) :
          IsClosed ({s : ℂ | s.im = 0} ∩ {s | 1 ≤ s.re}))
  have hDsub : D ⊆ {s | c < s.re ∧ s ≠ 1} := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    rintro rfl
    exact hz.2 ⟨by simp, by simp⟩
  have hstar : StarConvex ℝ 0 D := by
    intro y hy a b ha hb hab
    simp only [smul_zero, zero_add]
    have hy1 : c < y.re := hy.1
    have hy2 : ¬ (y.im = 0 ∧ 1 ≤ y.re) := hy.2
    refine ⟨?_, ?_⟩
    · show c < (b • y).re
      rw [Complex.smul_re, smul_eq_mul]
      rcases le_or_gt 0 y.re with h | h
      · nlinarith
      · nlinarith
    · rintro ⟨him, hre'⟩
      rw [Complex.smul_im, smul_eq_mul] at him
      rw [Complex.smul_re, smul_eq_mul] at hre'
      apply hy2
      have hb0 : b ≠ 0 := by rintro rfl; simp at hre'; linarith
      refine ⟨by rcases mul_eq_zero.1 him with h | h; exact absurd h hb0; exact h, ?_⟩
      have hb1 : b ≤ 1 := by linarith
      have : 0 < y.re := by
        by_contra hneg; push Not at hneg; nlinarith
      nlinarith
  have h0D : (0 : ℂ) ∈ D := ⟨by simpa using hc, by simp⟩
  have hpre : IsPreconnected D := (hstar.isPathConnected h0D).isConnected.isPreconnected
  have hGa : AnalyticOnNhd ℂ G D := (hG.mono hDsub).analyticOnNhd hDo
  have hZa : AnalyticOnNhd ℂ riemannZeta D := by
    apply DifferentiableOn.analyticOnNhd _ hDo
    intro z hz
    exact (differentiableAt_riemannZeta (hDsub hz).2).differentiableWithinAt
  have hz0 : (2 + I : ℂ) ∈ D := by
    refine ⟨?_, ?_⟩
    · show c < (2 + I).re
      simp; linarith
    · rintro ⟨h, _⟩; simp at h
  have hev : G =ᶠ[𝓝 (2 + I)] riemannZeta := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 + I) := by
      apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      show 1 < (2 + I).re
      simp
    filter_upwards [this] with z hz
    exact hre z hz
  have hsD : s ∈ D := by
    refine ⟨hs, ?_⟩
    rintro ⟨him, hre'⟩
    apply hs1
    have : s.re = 1 := le_antisymm (not_lt.1 h1) hre'
    apply Complex.ext <;> simp [this, him]
  exact hGa.eqOn_of_preconnected_of_eventuallyEq hZa hpre hz0 hev hsD

lemma differentiableOn_tsum_local {F : ℕ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hloc : ∀ s₀ ∈ U, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n, ∀ s ∈ Metric.ball s₀ r, ‖F n s‖ ≤ u n) :
    DifferentiableOn ℂ (fun s => ∑' n, F n s) U := by
  intro s₀ hs₀
  obtain ⟨r, hr, u, hu, hb⟩ := hloc s₀ hs₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU s₀ hs₀
  set V := Metric.ball s₀ (min r ε)
  have hVo : IsOpen V := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (fun s => ∑' n, F n s) V := by
    apply Complex.differentiableOn_tsum_of_summable_norm hu _ hVo
    · intro n w hw
      exact hb n w (Metric.ball_subset_ball (min_le_left _ _) hw)
    · intro n
      exact (hF n).mono (fun w hw => hεU (Metric.ball_subset_ball (min_le_right _ _) hw))
  have : V ∈ 𝓝 s₀ := Metric.ball_mem_nhds _ (lt_min hr hε)
  exact (hd.differentiableAt this).differentiableWithinAt

lemma hasDeriv_cpow (c : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  by_cases hc : c = 0
  · subst hc; simpa using hasDerivAt_const x (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hc

lemma contOn_cpow (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (uIcc a b) := by
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact (hasDeriv_cpow c (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt

lemma norm_cpow_le_of_le (c : ℂ) (hc : c.re ≤ 0) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    ‖(x : ℂ) ^ c‖ ≤ a ^ c.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le ha hx)]
  exact Real.rpow_le_rpow_of_nonpos ha hx hc

/-- trapezoid identity on `[a, a+h]` -/
lemma trap_identity (s : ℂ) {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    (h / 2 : ℂ) * (invPower s a + invPower s (a + h)) - ∫ x in a..a + h, invPower s x =
      -∫ x in a..a + h, (((x - a) * (x - a - h) / 2 : ℝ) : ℂ) *
          (-s * ((-s - 1) * (x : ℂ) ^ (-s - 1 - 1))) := by
  set P : ℝ → ℂ := fun x => (((x - a) * (x - a - h) / 2 : ℝ) : ℂ)
  set f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  set f1 : ℝ → ℂ := fun x => -s * (x : ℂ) ^ (-s - 1)
  set f2 : ℝ → ℂ := fun x => -s * ((-s - 1) * (x : ℂ) ^ (-s - 1 - 1))
  set H : ℝ → ℂ := fun x => P x * f1 x - (((x - a - h / 2 : ℝ)) : ℂ) * f x
  have hab : a ≤ a + h := by linarith
  have hderiv : ∀ x ∈ uIcc a (a + h), HasDerivAt H (P x * f2 x - f x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have hP : HasDerivAt P (((x - a - h / 2 : ℝ)) : ℂ) x := by
      have : HasDerivAt (fun x : ℝ => (x - a) * (x - a - h) / 2) (x - a - h / 2) x := by
        have h1 : HasDerivAt (fun y : ℝ => (y - a) * (y - a - h))
            (1 * (x - a - h) + (x - a) * 1) x :=
          ((hasDerivAt_id' x).sub_const a).mul (((hasDerivAt_id' x).sub_const a).sub_const h)
        have h2 := h1.div_const 2
        rw [show (1 * (x - a - h) + (x - a) * 1) / 2 = x - a - h / 2 by ring] at h2
        exact h2
      exact this.ofReal_comp
    have hQ : HasDerivAt (fun x : ℝ => (((x - a - h / 2 : ℝ)) : ℂ)) 1 x := by
      have : HasDerivAt (fun x : ℝ => (x - a - h / 2)) 1 x :=
        ((hasDerivAt_id x).sub_const a).sub_const (h / 2)
      simpa using this.ofReal_comp
    have hf : HasDerivAt f (f1 x) x := hasDeriv_cpow (-s) hx0
    have hf1 : HasDerivAt f1 (f2 x) x := (hasDeriv_cpow (-s - 1) hx0).const_mul (-s)
    refine ((hP.mul hf1).sub (hQ.mul hf)).congr_deriv ?_
    ring
  have hcont : ∀ c : ℂ, ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (uIcc a (a + h)) :=
    fun c => contOn_cpow c ha hab
  have hPc : Continuous P := by
    show Continuous (fun x : ℝ => (((x - a) * (x - a - h) / 2 : ℝ) : ℂ)); fun_prop
  have hint1 : IntervalIntegrable (fun x => P x * f2 x) MeasureTheory.volume a (a + h) := by
    apply ContinuousOn.intervalIntegrable
    exact hPc.continuousOn.mul (continuousOn_const.mul (continuousOn_const.mul (hcont _)))
  have hint2 : IntervalIntegrable f MeasureTheory.volume a (a + h) :=
    (hcont _).intervalIntegrable
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at key
  have hHa : H (a + h) - H a = -((h / 2 : ℂ) * (f a + f (a + h))) := by
    simp only [H, P]
    push_cast
    ring
  rw [hHa] at key
  show (h / 2 : ℂ) * (f a + f (a + h)) - ∫ x in a..a + h, f x = -∫ x in a..a + h, P x * f2 x
  linear_combination key

lemma trap_bound (s : ℂ) (hs : -2 ≤ s.re) {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ‖(h / 2 : ℂ) * (invPower s a + invPower s (a + h)) - ∫ x in a..a + h, invPower s x‖ ≤
      h ^ 3 * (‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2)) := by
  rw [trap_identity s ha hh, norm_neg]
  have hab : a ≤ a + h := by linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + h)
    (C := h ^ 2 * (‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2)))
    (f := fun x : ℝ => (((x - a) * (x - a - h) / 2 : ℝ) : ℂ) *
          (-s * ((-s - 1) * (x : ℂ) ^ (-s - 1 - 1)))) ?_
  · refine this.trans (le_of_eq ?_)
    rw [show a + h - a = h by ring, abs_of_pos hh]; ring
  intro x hx
  rw [uIoc_of_le hab] at hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1.le
  rw [norm_mul, norm_mul, norm_mul, norm_neg]
  have h1 : ‖((((x - a) * (x - a - h) / 2 : ℝ)) : ℂ)‖ ≤ h ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hx.1, hx.2]
  have h2 : ‖(-s - 1)‖ = ‖s + 1‖ := by rw [← norm_neg (-s - 1)]; congr 1; ring
  have h3 : ‖(x : ℂ) ^ (-s - 1 - 1)‖ ≤ a ^ (-s.re - 2) := by
    have := norm_cpow_le_of_le (-s - 1 - 1) (by simp; linarith) ha hx.1.le
    simpa [show -s.re - 1 - 1 = -s.re - 2 by ring] using this
  rw [h2]
  have : 0 ≤ ‖s‖ * ‖s + 1‖ := by positivity
  calc _ ≤ h ^ 2 * (‖s‖ * (‖s + 1‖ * a ^ (-s.re - 2))) := by
        apply mul_le_mul h1 _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
          (norm_nonneg _)
    _ = _ := by ring

lemma summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hp)
  simpa [Nat.cast_add] using this

lemma tendsto_cpow_zero {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun N : ℕ => ((((N : ℝ) + 1 : ℝ)) : ℂ) ^ c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 := (tendsto_rpow_neg_atTop (y := -c.re) (by linarith)).comp h1
  refine h2.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp, neg_neg]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]

/-- generic local summable bound -/
lemma local_bound {F : ℕ → ℂ → ℂ} {B : ℂ → ℝ} (hB : Continuous B)
    (hF : ∀ s : ℂ, -1 < s.re → ∀ n, ‖F n s‖ ≤ B s * ((n : ℝ) + 1) ^ (-s.re - 2))
    (s₀ : ℂ) (hs₀ : -1 < s₀.re) :
    ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ s ∈ Metric.ball s₀ r, ‖F n s‖ ≤ u n := by
  set δ := (s₀.re + 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall s₀ 1).exists_bound_of_continuousOn hB.continuousOn
  refine ⟨min 1 δ, lt_min one_pos hδ0, fun n => max M 0 * ((n : ℝ) + 1) ^ (-1 - δ),
    (summable_shift_rpow (by linarith)).mul_left _, ?_⟩
  intro n s hs
  have hs1 : dist s s₀ < 1 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs2 : dist s s₀ < δ := lt_of_lt_of_le hs (min_le_right _ _)
  have hre : |s.re - s₀.re| < δ := by
    rw [dist_eq_norm] at hs2
    have := Complex.abs_re_le_norm (s - s₀)
    simp at this; linarith
  have hsre : -1 < s.re := by rw [abs_lt] at hre; linarith
  refine (hF s hsre n).trans ?_
  have hBs : B s ≤ max M 0 := by
    have := hM s (Metric.mem_closedBall.2 hs1.le)
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hpow : ((n : ℝ) + 1) ^ (-s.re - 2) ≤ ((n : ℝ) + 1) ^ (-1 - δ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    rw [abs_lt] at hre; linarith
  calc B s * ((n : ℝ) + 1) ^ (-s.re - 2) ≤ max M 0 * ((n : ℝ) + 1) ^ (-s.re - 2) :=
        mul_le_mul_of_nonneg_right hBs (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)

lemma trapTerm_bound (s : ℂ) (hs : -2 ≤ s.re) (n : ℕ) :
    ‖trapezoidTerm s n‖ ≤ ‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ (-s.re - 2) := by
  have := trap_bound s hs (a := (n : ℝ) + 1) (h := 1) (by positivity) one_pos
  have e : trapezoidTerm s n = ((1 : ℝ) / 2 : ℂ) * (invPower s ((n : ℝ) + 1) +
      invPower s ((n : ℝ) + 1 + 1)) - ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 1 + 1), invPower s x := by
    simp only [trapezoidTerm]; push_cast; ring
  rw [e]
  simpa using this

lemma integral_invPower (s : ℂ) (hs : s ≠ 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, invPower s x = ((b : ℂ) ^ (-s + 1) - (a : ℂ) ^ (-s + 1)) / (-s + 1) := by
  unfold invPower
  rw [integral_cpow (Or.inr ⟨?_, ?_⟩)]
  · intro h; apply hs; linear_combination -h
  · rw [uIcc_of_le hab]; intro h; exact absurd h.1 (not_le.2 ha)

lemma trapTerm_closed (s : ℂ) (hs : s ≠ 1) (n : ℕ) :
    trapezoidTerm s n =
      ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) + (((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-s)) / 2 -
      ((((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-s + 1) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1) := by
  simp only [trapezoidTerm]
  rw [integral_invPower s hs (by positivity) (by linarith)]
  rfl

lemma differentiableOn_trapTerm (n : ℕ) :
    DifferentiableOn ℂ (fun s => trapezoidTerm s n) {s : ℂ | s ≠ 1} := by
  intro s hs
  have hs' : s ≠ 1 := hs
  have hne : (-s + 1) ≠ 0 := by intro h; apply hs'; linear_combination -h
  have hd : DifferentiableAt ℂ (fun s : ℂ =>
      ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) + (((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-s)) / 2 -
      ((((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-s + 1) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1)) s := by
    have c1 : ((((n : ℝ) + 1 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ) + 1 ≠ 0)
    have c2 : ((((n : ℝ) + 1 + 1 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (n:ℝ) + 1 + 1 ≠ 0)
    apply DifferentiableAt.sub
    · apply DifferentiableAt.div_const
      exact (differentiableAt_id.neg.const_cpow (Or.inl c1)).add
        (differentiableAt_id.neg.const_cpow (Or.inl c2))
    · have h1 : DifferentiableAt ℂ (fun s : ℂ => (((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-s + 1) -
          (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s + 1)) s :=
        ((differentiableAt_id.neg.add_const 1).const_cpow (Or.inl c2)).sub
          ((differentiableAt_id.neg.add_const 1).const_cpow (Or.inl c1))
      have h2 : DifferentiableAt ℂ (fun s : ℂ => -s + 1) s := differentiableAt_id.neg.add_const 1
      exact h1.div h2 hne
  have : (fun s => trapezoidTerm s n) =ᶠ[𝓝 s] (fun s : ℂ =>
      ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) + (((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-s)) / 2 -
      ((((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-s + 1) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1)) := by
    filter_upwards [isOpen_ne.mem_nhds hs'] with z hz
    exact trapTerm_closed z hz n
  exact (hd.congr_of_eventuallyEq this).differentiableWithinAt

lemma trap_partial (s : ℂ) (hs : s ≠ 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, trapezoidTerm s n =
      ∑ n ∈ Finset.range N, (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) +
      ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - 1) / 2 -
      ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-s + 1) - 1) / (-s + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, trapTerm_closed s hs N]
    push_cast
    ring

lemma summable_f (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) := by
  apply Summable.of_norm
  have := summable_shift_rpow (p := -s.re) (by linarith)
  refine this.congr (fun n => ?_)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

lemma tsum_f (s : ℂ) (hs : 1 < s.re) :
    ∑' n : ℕ, (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  congr 1; ext n
  rw [Complex.cpow_neg, one_div]; push_cast; rfl

lemma summable_trap (s : ℂ) (hs : -1 < s.re) :
    Summable (fun n : ℕ => ‖trapezoidTerm s n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => trapTerm_bound s (by linarith) n) ?_
  exact (summable_shift_rpow (by linarith)).mul_left _

lemma trap_value_re (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, trapezoidTerm s n := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hsum := (summable_trap s (by linarith)).of_norm
  have h1 := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, trapezoidTerm s n) atTop
      (𝓝 (riemannZeta s + (0 - 1) / 2 - (0 - 1) / (-s + 1))) := by
    simp_rw [trap_partial s hs1]
    refine ((?_ : Tendsto _ _ _).add ((tendsto_cpow_zero (c := -s) (by simp; linarith)).sub_const
      1 |>.div_const 2)).sub
      (((tendsto_cpow_zero (c := -s + 1) (by simp; linarith)).sub_const 1).div_const _)
    rw [← tsum_f s hs]
    exact (summable_f s hs).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique h1 h2
  rw [this]
  have hne : (-s + 1) ≠ 0 := by intro h; apply hs1; linear_combination -h
  have hne' : (s - 1) ≠ 0 := sub_ne_zero.2 hs1
  field_simp
  ring

lemma trap_part (s : ℂ) (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, trapezoidTerm s n := by
  symm
  refine zeta_ext (c := -1) (by norm_num) ?_ (fun s hs => (trap_value_re s hs).symm) s hs hs1
  have hU : IsOpen {s : ℂ | -1 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  apply DifferentiableOn.add
  · apply DifferentiableOn.add_const
    intro z hz
    have hg : DifferentiableAt ℂ (fun s : ℂ => s - 1) z := differentiableAt_id.sub_const 1
    exact ((differentiableAt_const (1 : ℂ)).div hg (sub_ne_zero.2 hz.2)).differentiableWithinAt
  · apply differentiableOn_tsum_local hU
    · intro n; exact (differentiableOn_trapTerm n).mono (fun z hz => hz.2)
    · intro s₀ hs₀
      refine local_bound (B := fun s => ‖s‖ * ‖s + 1‖) (by fun_prop) ?_ s₀ hs₀.1
      intro s hs n
      exact trapTerm_bound s (by linarith) n

lemma cpow_succ' (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (-s + 1) = (x : ℂ) * invPower s x := by
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hx.ne'), Complex.cpow_one]
  unfold invPower; ring

lemma T_closed2 (s : ℂ) (hs : s ≠ 1) (n : ℕ) :
    trapezoidTerm s n = (invPower s ((n : ℝ) + 1) + invPower s ((n : ℝ) + 1 + 1)) / 2 -
      (((n : ℂ) + 1 + 1) * invPower s ((n : ℝ) + 1 + 1) -
        ((n : ℂ) + 1) * invPower s ((n : ℝ) + 1)) / (-s + 1) := by
  rw [trapTerm_closed s hs n, cpow_succ' s (by positivity), cpow_succ' s (by positivity)]
  unfold invPower; push_cast; ring

lemma sym_closed (s : ℂ) (n : ℕ) :
    symmetricTerm s n = ((n : ℂ) + 2 + s) * invPower s ((n : ℝ) + 1 + 1 + 1) -
      ((n : ℂ) + 2 - s) * invPower s ((n : ℝ) + 1) := by
  simp only [symmetricTerm, invPower, Complex.cpow_neg]
  rw [show ((n : ℂ) + 2 + 1) = (((n : ℝ) + 1 + 1 + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((n : ℂ) + 2 - 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring]
  ring

lemma sym_eq_T2 (s : ℂ) (hs : s ≠ 1) (n : ℕ) :
    symmetricTerm s n = (s - 1) * (((2 : ℝ) / 2 : ℂ) * (invPower s ((n : ℝ) + 1) +
      invPower s ((n : ℝ) + 1 + 2)) - ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 1 + 2), invPower s x) := by
  have hne : (-s + 1) ≠ 0 := by intro h; apply hs; linear_combination -h
  rw [integral_invPower s hs (by positivity) (by linarith), cpow_succ' s (by positivity),
    cpow_succ' s (by positivity), sym_closed]
  rw [show ((n : ℝ) + 1 + 2) = (n : ℝ) + 1 + 1 + 1 by ring]
  field_simp
  push_cast
  ring

lemma sym_bound (s : ℂ) (hs : -1 < s.re) (n : ℕ) :
    ‖symmetricTerm s n‖ ≤ (8 * ‖s - 1‖ * ‖s‖ * ‖s + 1‖) * ((n : ℝ) + 1) ^ (-s.re - 2) := by
  by_cases hs1 : s = 1
  · subst hs1
    have : symmetricTerm 1 n = 0 := by
      have e1 : ((n : ℂ) + 2 + 1) = ((n + 3 : ℕ) : ℂ) := by push_cast; ring
      have e2 : ((n : ℂ) + 2 - 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      simp only [symmetricTerm, Complex.cpow_one]
      rw [e1, e2, div_self (Nat.cast_ne_zero.2 (by omega)),
        div_self (Nat.cast_ne_zero.2 (by omega)), sub_self]
    rw [this, norm_zero]; simp
  rw [sym_eq_T2 s hs1, norm_mul]
  have := trap_bound s (by linarith) (a := (n : ℝ) + 1) (h := 2) (by positivity) two_pos
  calc ‖s - 1‖ * ‖_‖ ≤ ‖s - 1‖ * (2 ^ 3 * (‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ (-s.re - 2))) :=
        mul_le_mul_of_nonneg_left (by simpa using this) (norm_nonneg _)
    _ = _ := by ring

lemma summable_sym (s : ℂ) (hs : -1 < s.re) :
    Summable (fun n : ℕ => ‖symmetricTerm s n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => sym_bound s hs n) ?_
  exact (summable_shift_rpow (by linarith)).mul_left _

lemma sym_rel (s : ℂ) (hs : s ≠ 1) (n : ℕ) :
    symmetricTerm s n = (s - 1) * (trapezoidTerm s n + trapezoidTerm s (n + 1)) +
      (s - 1) / 2 * ((invPower s ((n : ℝ) + 1 + 1 + 1) - invPower s ((n : ℝ) + 1 + 1)) -
        (invPower s ((n : ℝ) + 1 + 1) - invPower s ((n : ℝ) + 1))) := by
  have hne : (-s + 1) ≠ 0 := by intro h; apply hs; linear_combination -h
  rw [sym_closed, T_closed2 s hs, T_closed2 s hs]
  push_cast
  field_simp
  ring

lemma diff_bound (s : ℂ) (hs : -1 < s.re) (x : ℝ) (hx : 0 < x) :
    ‖invPower s (x + 1) - invPower s x‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [invPower]
  have h : invPower s (x + 1) - invPower s x = -s * ∫ y in x..x + 1, (y : ℂ) ^ (-s - 1) := by
    rw [integral_cpow (Or.inr ⟨?_, ?_⟩)]
    · have : (-s - 1 + 1) = -s := by ring
      rw [this]; unfold invPower; field_simp
    · intro h; apply hs0; linear_combination -h
    · rw [uIcc_of_le (by linarith)]; intro h; exact absurd h.1 (not_le.2 hx)
  rw [h, norm_mul, norm_neg]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + 1)
    (C := x ^ (-s.re - 1)) (f := fun y : ℝ => (y : ℂ) ^ (-s - 1)) ?_
  · simpa using this
  intro y hy
  rw [uIoc_of_le (by linarith)] at hy
  have := norm_cpow_le_of_le (-s - 1) (by simp; linarith) hx hy.1.le
  simpa using this

lemma tendsto_diff (s : ℂ) (hs : -1 < s.re) :
    Tendsto (fun N : ℕ => invPower s ((N : ℝ) + 1 + 1) - invPower s ((N : ℝ) + 1)) atTop
      (𝓝 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ => ‖s‖ * ((N : ℝ) + 1) ^ (-s.re - 1))
    (fun N => ?_) ?_
  · exact diff_bound s hs ((N : ℝ) + 1) (by positivity)
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 := (tendsto_rpow_neg_atTop (y := s.re + 1) (by linarith)).comp h1
  have h3 := h2.const_mul ‖s‖
  simp only [mul_zero] at h3
  refine h3.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp]
  congr 2; ring

lemma sym_part (s : ℂ) (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (s + (s + 1) / (2 : ℂ) ^ s + ∑' n : ℕ, symmetricTerm s n) / (2 * (s - 1)) := by
  set Z := ∑' n : ℕ, trapezoidTerm s n with hZ
  have hz := trap_part s hs hs1
  have hT := (summable_trap s hs).of_norm.hasSum.tendsto_sum_nat
  have hS := (summable_sym s hs).of_norm.hasSum.tendsto_sum_nat
  set d : ℕ → ℂ := fun N => invPower s ((N : ℝ) + 1 + 1) - invPower s ((N : ℝ) + 1) with hd
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, symmetricTerm s n =
      (s - 1) * (∑ n ∈ Finset.range N, trapezoidTerm s n +
        (∑ n ∈ Finset.range (N + 1), trapezoidTerm s n - trapezoidTerm s 0)) +
      (s - 1) / 2 * (d N - d 0) := by
    intro N
    rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun n _ => sym_rel s hs1 n),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have htel : ∑ i ∈ Finset.range N, ((invPower s ((i : ℝ) + 1 + 1 + 1) -
        invPower s ((i : ℝ) + 1 + 1)) - (invPower s ((i : ℝ) + 1 + 1) - invPower s ((i : ℝ) + 1)))
        = d N - d 0 := by
      have := Finset.sum_range_sub d N
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hd]; push_cast; ring
    rw [htel]
    ring
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, symmetricTerm s n) atTop
      (𝓝 ((s - 1) * (Z + (Z - trapezoidTerm s 0)) + (s - 1) / 2 * (0 - d 0))) := by
    simp_rw [hpart]
    refine (tendsto_const_nhds.mul (hT.add ((?_ : Tendsto _ _ _).sub_const _))).add
      (tendsto_const_nhds.mul ((tendsto_diff s hs).sub_const _))
    exact hT.comp (tendsto_add_atTop_nat 1)
  have hval := tendsto_nhds_unique hS hlim
  rw [hval]
  have hT0 := T_closed2 s hs1 0
  have hne : (-s + 1) ≠ 0 := by intro h; apply hs1; linear_combination -h
  have hne' : (s - 1) ≠ 0 := sub_ne_zero.2 hs1
  have h1 : invPower s ((0 : ℕ) + 1) = 1 := by simp [invPower]
  have h2 : invPower s ((0 : ℕ) + 1 + 1) = ((2 : ℂ) ^ s)⁻¹ := by
    simp only [invPower, Complex.cpow_neg]; norm_num
  simp only [hd]
  simp only [Nat.cast_zero] at hT0 h1 h2 ⊢
  rw [hT0, h1, h2]
  have h2s : (2 : ℂ) ^ s ≠ 0 := by simp
  rw [hz]
  field_simp
  ring

/-! ## Hasse series -/

noncomputable def D (n : ℕ) (a : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * (n.choose j : ℂ) * ((j : ℂ) + 1) ^ (-a)

noncomputable def w (n : ℕ) (t : ℝ) : ℝ := Real.exp (-t) * (1 - Real.exp (-t)) ^ n

noncomputable def R (n : ℕ) (a : ℂ) : ℂ :=
  (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * (w n t : ℂ)

lemma hasse_eq (s : ℂ) (n : ℕ) : hasseTerm s n = D n (s - 1) / ((n : ℂ) + 1) := by
  unfold hasseTerm D
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show (1 - s) = -(s - 1) by ring]

lemma choose_rel (n j : ℕ) (hj : j ≤ n + 1) :
    ((n + 1).choose j : ℂ) * ((j : ℂ) + 1) =
      ((n : ℂ) + 2) * ((n + 1).choose j : ℂ) - ((n : ℂ) + 1) * (n.choose j : ℂ) := by
  have h := Nat.choose_mul_succ_eq n j
  have h' : ((n.choose j : ℕ) : ℂ) * ((n : ℂ) + 1) =
      ((n + 1).choose j : ℂ) * (((n : ℂ) + 1) - (j : ℂ)) := by
    have := congrArg (fun x : ℕ => (x : ℂ)) h
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [this, Nat.cast_sub hj]; push_cast; ring
  linear_combination h'

lemma D_rec (n : ℕ) (a : ℂ) :
    D (n + 1) a = ((n : ℂ) + 2) * D (n + 1) (a + 1) - ((n : ℂ) + 1) * D n (a + 1) := by
  have hpow : ∀ j : ℕ, ((j : ℂ) + 1) ^ (-a) = ((j : ℂ) + 1) * ((j : ℂ) + 1) ^ (-(a + 1)) := by
    intro j
    have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [show -a = -(a + 1) + 1 by ring, Complex.cpow_add _ _ hj, Complex.cpow_one]; ring
  have hext : D n (a + 1) = ∑ j ∈ Finset.range (n + 1 + 1),
      (-1 : ℂ) ^ j * (n.choose j : ℂ) * ((j : ℂ) + 1) ^ (-(a + 1)) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self]; simp [D]
  rw [hext]
  unfold D
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [hpow j]
  linear_combination ((-1 : ℂ) ^ j * ((j : ℂ) + 1) ^ (-(a + 1))) * choose_rel n j hj'

lemma contOn_cpow_Ioi (c : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ c) (Ioi 0) :=
  fun _ hx => (hasDeriv_cpow c hx).continuousAt.continuousWithinAt

lemma integ_of_bound {g : ℝ → ℂ} {c K : ℝ} (hc : 0 < c) (hg : ContinuousOn g (Ioi 0))
    (hb : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ K * (Real.exp (-t) * t ^ (c - 1))) :
    MeasureTheory.IntegrableOn g (Ioi 0) := by
  refine ((Real.GammaIntegral_convergent hc).const_mul K).mono'
    (hg.aestronglyMeasurable measurableSet_Ioi) ?_
  exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hb

lemma binom_exp (n : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * Real.exp (-(((j : ℝ) + 1) * t))
      = w n t := by
  unfold w
  rw [show (1 - Real.exp (-t)) = (-Real.exp (-t)) + 1 by ring, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show -(((j : ℝ) + 1) * t) = (-t) + (j : ℝ) * (-t) by ring, Real.exp_add,
    Real.exp_nat_mul, neg_pow]
  simp; ring

lemma one_div_cpow' (r : ℝ) (hr : 0 < r) (a : ℂ) :
    (1 / (r : ℂ)) ^ a = (((r : ℝ) : ℂ) ^ (-a)) := by
  rw [Complex.cpow_neg, one_div, Complex.inv_cpow]
  rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm

lemma D_eq_R_base (n : ℕ) (a : ℂ) (ha : 0 < a.re) : D n a = R n a := by
  have hG : Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have hj : ∀ j : ℕ, ((j : ℂ) + 1) ^ (-a) = (Gamma a)⁻¹ *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * (Real.exp (-(((j : ℝ) + 1) * t)) : ℂ) := by
    intro j
    have := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha (r := (j : ℝ) + 1) (by positivity)
    have e : ∀ t : ℝ, (Real.exp (-(((j : ℝ) + 1) * t)) : ℂ) =
        Complex.exp (-((((j : ℝ) + 1 : ℝ) : ℂ) * (t : ℂ))) := by
      intro t; rw [Complex.ofReal_exp]; push_cast; ring_nf
    simp_rw [e, this]
    rw [one_div_cpow' _ (by positivity)]
    field_simp
    push_cast; ring
  have hint : ∀ j : ℕ, MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (a - 1) * (Real.exp (-(((j : ℝ) + 1) * t)) : ℂ)) (Ioi 0) := by
    intro j
    refine integ_of_bound (K := 1) ha ?_ ?_
    · apply (contOn_cpow_Ioi _).mul
      exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    · intro t ht
      have h1 : ‖(t : ℂ) ^ (a - 1)‖ = t ^ (a.re - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
      have h2 : ‖((Real.exp (-(((j : ℝ) + 1) * t)) : ℝ) : ℂ)‖ = Real.exp (-(((j : ℝ) + 1) * t)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [norm_mul, h1, h2, one_mul, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.2
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
  unfold D R
  simp_rw [hj]
  calc ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * (n.choose j : ℂ) * ((Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * (Real.exp (-(((j : ℝ) + 1) * t)) : ℂ))
      = (Gamma a)⁻¹ * ∑ j ∈ Finset.range (n + 1), ∫ t in Ioi (0 : ℝ),
          (-1 : ℂ) ^ j * (n.choose j : ℂ) *
            ((t : ℂ) ^ (a - 1) * (Real.exp (-(((j : ℝ) + 1) * t)) : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [MeasureTheory.integral_const_mul]; ring
    _ = (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), ∑ j ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ j * (n.choose j : ℂ) *
            ((t : ℂ) ^ (a - 1) * (Real.exp (-(((j : ℝ) + 1) * t)) : ℂ)) := by
        rw [MeasureTheory.integral_finsetSum]
        intro j _
        exact ((hint j).const_mul _)
    _ = _ := by
        congr 1
        apply MeasureTheory.integral_congr_ae
        filter_upwards with t
        rw [← binom_exp n t]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

lemma one_sub_exp_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t ∧ 1 - Real.exp (-t) ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  · have := Real.one_sub_le_exp_neg t; linarith
  · have := Real.exp_pos (-t); linarith

lemma w_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ w m t := by
  unfold w
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (one_sub_exp_bounds ht).1 _)

lemma w_le (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : w m t ≤ Real.exp (-t) * t ^ m := by
  unfold w
  obtain ⟨h0, h1, _⟩ := one_sub_exp_bounds ht
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 m) (Real.exp_pos _).le

lemma w_cont (m : ℕ) : Continuous (w m) := by unfold w; fun_prop

lemma norm_tw_le (b : ℂ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ b * (w m t : ℂ)‖ ≤ Real.exp (-t) * t ^ (b.re + m) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Real.norm_of_nonneg (w_nonneg m ht.le), Real.rpow_add ht, Real.rpow_natCast]
  calc t ^ b.re * w m t ≤ t ^ b.re * (Real.exp (-t) * t ^ m) :=
        mul_le_mul_of_nonneg_left (w_le m ht.le) (by positivity)
    _ = _ := by ring

lemma integ_tw (b : ℂ) (m : ℕ) (h : 0 < b.re + m + 1) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ b * (w m t : ℂ)) (Ioi 0) := by
  refine integ_of_bound (K := 1) h ?_ ?_
  · exact (contOn_cpow_Ioi b).mul (Complex.continuous_ofReal.comp (w_cont m)).continuousOn
  · intro t ht
    rw [one_mul, show b.re + m + 1 - 1 = b.re + m by ring]
    exact norm_tw_le b m ht

noncomputable def wd (n : ℕ) (t : ℝ) : ℝ :=
  -(((n : ℝ) + 2) * w (n + 1) t - ((n : ℝ) + 1) * w n t)

lemma hasDerivAt_w (n : ℕ) (t : ℝ) : HasDerivAt (w (n + 1)) (wd n t) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    exact ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 - Real.exp (-t)) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ n * (Real.exp (-t))) t := by
    have := ((hasDerivAt_const t (1 : ℝ)).sub h1).pow (n + 1)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply]; push_cast; ring
  refine (h1.mul h2).congr_deriv ?_
  unfold wd w
  push_cast
  ring

lemma IBP_identity (n : ℕ) (a : ℂ) (ha : -((n : ℝ) + 1) < a.re) :
    R (n + 1) a = ((n : ℂ) + 2) * R (n + 1) (a + 1) - ((n : ℂ) + 1) * R n (a + 1) := by
  have hIa : MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ a * (w (n + 1) t : ℂ)) (Ioi 0) :=
    integ_tw a (n + 1) (by push_cast; linarith)
  have hIb : MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ a * (w n t : ℂ)) (Ioi 0) :=
    integ_tw a n (by linarith)
  have hIc : MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * (w (n + 1) t : ℂ))
      (Ioi 0) := integ_tw (a - 1) (n + 1) (by simp; linarith)
  -- integration by parts
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := fun t : ℝ => (t : ℂ) ^ a) (u' := fun t : ℝ => a * (t : ℂ) ^ (a - 1))
    (v := fun t : ℝ => (w (n + 1) t : ℂ)) (v' := fun t : ℝ => (wd n t : ℂ))
    (fun t ht => hasDeriv_cpow a ht) (fun t _ => (hasDerivAt_w n t).ofReal_comp) ?_ ?_ ?_ ?_
  rotate_left
  · -- integrable u * v'
    have : (fun t : ℝ => (t : ℂ) ^ a) * (fun t : ℝ => (wd n t : ℂ)) =
        fun t : ℝ => -(((n : ℂ) + 2) * ((t : ℂ) ^ a * (w (n + 1) t : ℂ)) -
          ((n : ℂ) + 1) * ((t : ℂ) ^ a * (w n t : ℂ))) := by
      ext t; simp only [Pi.mul_apply, wd]; push_cast; ring
    rw [this]
    exact ((hIa.const_mul _).sub (hIb.const_mul _)).neg
  · have : (fun t : ℝ => a * (t : ℂ) ^ (a - 1)) * (fun t : ℝ => (w (n + 1) t : ℂ)) =
        fun t : ℝ => a * ((t : ℂ) ^ (a - 1) * (w (n + 1) t : ℂ)) := by
      ext t; simp only [Pi.mul_apply]; ring
    rw [this]
    exact hIc.const_mul _
  · -- limit at 0
    have hc : 0 < a.re + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlim : Tendsto (fun t : ℝ => t ^ (a.re + ((n + 1 : ℕ) : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 _ (Or.inr hc.le)).tendsto
      rw [Real.zero_rpow hc.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' _ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    refine (norm_tw_le a (n + 1) ht').trans ?_
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc Real.exp (-t) * t ^ (a.re + ((n + 1 : ℕ) : ℝ)) ≤ 1 * t ^ (a.re + ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  · -- limit at ∞
    have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re 1 one_pos
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    show ‖(t : ℂ) ^ a * (w (n + 1) t : ℂ)‖ ≤ t ^ a.re * Real.exp (-1 * t)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
      Real.norm_of_nonneg (w_nonneg _ ht.le)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold w
    obtain ⟨h0, _, h2⟩ := one_sub_exp_bounds ht.le
    rw [neg_one_mul]
    calc Real.exp (-t) * (1 - Real.exp (-t)) ^ (n + 1) ≤ Real.exp (-t) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h2) (Real.exp_pos _).le
      _ = _ := mul_one _
  -- now assemble
  simp only [sub_zero, zero_sub] at hibp
  have hsplit : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ a * (wd n t : ℂ) =
      -(((n : ℂ) + 2) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ a * (w (n + 1) t : ℂ)) +
        ((n : ℂ) + 1) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ a * (w n t : ℂ) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_neg, ← MeasureTheory.integral_add]
    · congr 1; ext t; simp only [wd]; push_cast; ring
    · exact (hIa.const_mul _).neg
    · exact hIb.const_mul _
  have hu' : ∫ t in Ioi (0 : ℝ), a * (t : ℂ) ^ (a - 1) * (w (n + 1) t : ℂ) =
      a * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * (w (n + 1) t : ℂ) := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext t; ring
  rw [hsplit, hu'] at hibp
  unfold R
  simp only [add_sub_cancel_right]
  have hGa : (Gamma (a + 1))⁻¹ * a = (Gamma a)⁻¹ := by
    by_cases ha0 : a = 0
    · subst ha0; simp [Complex.Gamma_zero]
    · rw [Complex.Gamma_add_one a ha0, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ ha0,
        one_mul]
  rw [← hGa]
  linear_combination (Gamma (a + 1))⁻¹ * hibp

lemma integ_real (b : ℝ) (m : ℕ) (h : 0 < b + m) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (b - 1) * w m t) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent h).mono' ?_ ?_
  · exact ((continuousOn_id.rpow_const (fun x (hx : x ∈ Ioi (0:ℝ)) => Or.inl (ne_of_gt hx))).mul
      (w_cont m).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have ht' : (0 : ℝ) < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (w_nonneg m ht'.le))]
    rw [show b + m - 1 = (b - 1) + m by ring, Real.rpow_add ht', Real.rpow_natCast]
    calc t ^ (b - 1) * w m t ≤ t ^ (b - 1) * (Real.exp (-t) * t ^ m) :=
          mul_le_mul_of_nonneg_left (w_le m ht'.le) (by positivity)
      _ = _ := by ring

lemma log_partial {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (M : ℕ) :
    ∑ n ∈ Finset.range M, y ^ (n + 1) / ((n : ℝ) + 1) ≤ -Real.log (1 - y) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg h0]; exact h1)
  exact sum_le_hasSum _ (fun i _ => by positivity) hs

lemma wsum_bound (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (M : ℕ) :
    ∑ n ∈ Finset.range M, w (n + N) t / (((n + N : ℕ) : ℝ) + 1) ≤ Real.exp (-t) * t ^ N := by
  obtain ⟨h0, h1, h2⟩ := one_sub_exp_bounds ht.le
  set y := 1 - Real.exp (-t) with hy
  have hylt : y < 1 := by have := Real.exp_pos (-t); linarith
  have hlog : -Real.log (1 - y) = t := by
    rw [hy, sub_sub_cancel, Real.log_exp]; ring
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hterm : ∀ n : ℕ, w (n + (K + 1)) t / (((n + (K + 1) : ℕ) : ℝ) + 1) ≤
      Real.exp (-t) * y ^ K * (y ^ (n + 1) / ((n : ℝ) + 1)) := by
    intro n
    unfold w
    rw [← hy, div_le_iff₀ (by positivity)]
    have : y ^ (n + (K + 1)) = y ^ K * y ^ (n + 1) := by rw [← pow_add]; ring_nf
    rw [this]
    have hn : ((n : ℝ) + 1) ≤ ((n + (K + 1) : ℕ) : ℝ) + 1 := by push_cast; linarith [(K.cast_nonneg : (0:ℝ) ≤ K)]
    have hp : 0 ≤ Real.exp (-t) * y ^ K * y ^ (n + 1) := by positivity
    calc Real.exp (-t) * (y ^ K * y ^ (n + 1)) = Real.exp (-t) * y ^ K * y ^ (n + 1) / ((n:ℝ)+1) * ((n:ℝ)+1) := by
          field_simp
      _ ≤ _ := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hn (by positivity)
  calc _ ≤ ∑ n ∈ Finset.range M, Real.exp (-t) * y ^ K * (y ^ (n + 1) / ((n : ℝ) + 1)) :=
        Finset.sum_le_sum (fun n _ => hterm n)
    _ = Real.exp (-t) * y ^ K * ∑ n ∈ Finset.range M, y ^ (n + 1) / ((n : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-t) * y ^ K * t := by
        rw [← hlog]; exact mul_le_mul_of_nonneg_left (log_partial h0 hylt M) (by positivity)
    _ ≤ Real.exp (-t) * t ^ K * t := by
        gcongr
    _ = _ := by ring

lemma summable_I (b : ℝ) (N : ℕ) (hN : 1 ≤ N) (h : 0 < b + N) :
    Summable (fun n : ℕ => (∫ t in Ioi (0 : ℝ), t ^ (b - 1) * w n t) / ((n : ℝ) + 1)) := by
  rw [← summable_nat_add_iff N]
  refine summable_of_sum_range_le (c := ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (b + N - 1))
    (fun n => ?_) (fun M => ?_)
  · apply div_nonneg _ (by positivity)
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      (fun _ ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (w_nonneg _ (le_of_lt ht)))
  · have hint : ∀ n : ℕ, MeasureTheory.IntegrableOn
        (fun t : ℝ => t ^ (b - 1) * w (n + N) t / (((n + N : ℕ) : ℝ) + 1)) (Ioi 0) := by
      intro n
      refine (integ_real b (n + N) ?_).div_const _
      push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    calc ∑ i ∈ Finset.range M, (∫ t in Ioi (0 : ℝ), t ^ (b - 1) * w (i + N) t) /
          (((i + N : ℕ) : ℝ) + 1)
        = ∑ i ∈ Finset.range M, ∫ t in Ioi (0 : ℝ), t ^ (b - 1) * w (i + N) t /
          (((i + N : ℕ) : ℝ) + 1) := by
          apply Finset.sum_congr rfl; intro i _
          rw [MeasureTheory.integral_div]
      _ = ∫ t in Ioi (0 : ℝ), ∑ i ∈ Finset.range M, t ^ (b - 1) * w (i + N) t /
          (((i + N : ℕ) : ℝ) + 1) := by
          rw [MeasureTheory.integral_finsetSum]
          intro i _; exact hint i
      _ ≤ _ := by
          apply MeasureTheory.setIntegral_mono_on
          · exact MeasureTheory.integrable_finsetSum _ (fun i _ => hint i)
          · exact Real.GammaIntegral_convergent h
          · exact measurableSet_Ioi
          · intro t ht
            have ht' : (0:ℝ) < t := ht
            have := wsum_bound N hN ht' M
            calc ∑ i ∈ Finset.range M, t ^ (b - 1) * w (i + N) t / (((i + N : ℕ) : ℝ) + 1)
                = t ^ (b - 1) * ∑ i ∈ Finset.range M, w (i + N) t / (((i + N : ℕ) : ℝ) + 1) := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
              _ ≤ t ^ (b - 1) * (Real.exp (-t) * t ^ N) :=
                  mul_le_mul_of_nonneg_left this (by positivity)
              _ = _ := by
                  rw [show b + N - 1 = (b - 1) + N by ring, Real.rpow_add ht', Real.rpow_natCast]
                  ring

lemma D_eq_R (n : ℕ) (a : ℂ) (ha : -(n : ℝ) < a.re) : D n a = R n a := by
  induction n generalizing a with
  | zero => exact D_eq_R_base 0 a (by simpa using ha)
  | succ n ih =>
    have key : ∀ k : ℕ, ∀ a : ℂ, -((n : ℝ) + 1) < a.re → 0 < a.re + k →
        D (n + 1) a = R (n + 1) a := by
      intro k
      induction k with
      | zero => intro a _ h; exact D_eq_R_base _ a (by simpa using h)
      | succ k ihk =>
        intro a h1 h2
        by_cases hpos : 0 < a.re
        · exact D_eq_R_base _ a hpos
        rw [D_rec, IBP_identity n a h1]
        have e1 : (a + 1).re = a.re + 1 := by simp
        rw [ihk (a + 1) (by rw [e1]; linarith) (by rw [e1]; push_cast at h2; linarith),
          ih (a + 1) (by rw [e1]; linarith)]
    obtain ⟨k, hk⟩ := exists_nat_gt (-a.re)
    exact key k a (by push_cast at ha; linarith) (by linarith)

lemma norm_R_le (n : ℕ) (a : ℂ) :
    ‖R n a‖ ≤ ‖(Gamma a)⁻¹‖ * ∫ t in Ioi (0 : ℝ), t ^ (a.re - 1) * w n t := by
  unfold R
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : (0:ℝ) < t := ht
  simp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_real,
    Real.norm_of_nonneg (w_nonneg n ht'.le)]
  simp

noncomputable def II (b : ℝ) (n : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (b - 1) * w n t

lemma II_nonneg (b : ℝ) (n : ℕ) : 0 ≤ II b n :=
  MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    (fun _ ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (w_nonneg _ (le_of_lt ht)))

lemma hasse_bound (s : ℂ) (n : ℕ) (hn : -(n : ℝ) < (s - 1).re) :
    ‖hasseTerm s n‖ ≤ ‖(Gamma (s - 1))⁻¹‖ * (II (s - 1).re n / ((n : ℝ) + 1)) := by
  rw [hasse_eq, D_eq_R n _ hn, norm_div]
  have : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [this, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (norm_R_le n _) (by positivity)

lemma II_mono (x c₁ c₂ : ℝ) (n : ℕ) (h1 : c₁ ≤ x) (h2 : x ≤ c₂) (hn : 0 < c₁ + n) :
    II x n ≤ II c₁ n + II c₂ n := by
  unfold II
  have i1 := integ_real c₁ n hn
  have i2 := integ_real c₂ n (by linarith)
  rw [← MeasureTheory.integral_add i1 i2]
  apply MeasureTheory.setIntegral_mono_on (integ_real x n (by linarith)) (i1.add i2)
    measurableSet_Ioi
  intro t ht
  have ht' : (0:ℝ) < t := ht
  have hw := w_nonneg n ht'.le
  have : t ^ (x - 1) ≤ t ^ (c₁ - 1) + t ^ (c₂ - 1) := by
    rcases le_or_gt t 1 with h | h
    · have := Real.rpow_le_rpow_of_exponent_ge ht' h (show c₁ - 1 ≤ x - 1 by linarith)
      have := Real.rpow_nonneg ht'.le (c₂ - 1)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h.le (show x - 1 ≤ c₂ - 1 by linarith)
      have := Real.rpow_nonneg ht'.le (c₁ - 1)
      linarith
  simp only [Pi.add_apply]
  nlinarith

lemma hasse_diff (n : ℕ) : Differentiable ℂ (fun s => hasseTerm s n) := by
  unfold hasseTerm
  apply Differentiable.div_const
  apply Differentiable.fun_sum
  intro j _
  apply Differentiable.const_mul
  apply Differentiable.const_cpow (differentiable_const _ |>.sub differentiable_id)
  left
  exact_mod_cast Nat.succ_ne_zero j

lemma summable_hasse (s : ℂ) : Summable (fun n : ℕ => ‖hasseTerm s n‖) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 - s.re)
  have hre : (s - 1).re = s.re - 1 := by simp
  have hsI := summable_I (s - 1).re (k + 1) (by omega) (by rw [hre]; push_cast; linarith)
  rw [← summable_nat_add_iff (k + 1)]
  rw [← summable_nat_add_iff (k + 1)] at hsI
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (hsI.mul_left ‖(Gamma (s - 1))⁻¹‖)
  refine (hasse_bound s (n + (k + 1)) ?_).trans (le_of_eq rfl)
  rw [hre]; push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

lemma hasse_local (s₀ : ℂ) : ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
    ∀ n, ∀ s ∈ Metric.ball s₀ r, ‖hasseTerm s n‖ ≤ u n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 - s₀.re)
  set N := k + 1 with hNdef
  set c₁ := s₀.re - 1 - 1 / 2
  set c₂ := s₀.re - 1 + 1 / 2
  have hc₁ : 0 < c₁ + N := by simp only [c₁, N]; push_cast; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall s₀ 1).exists_bound_of_continuousOn
    (f := fun s : ℂ => (Gamma (s - 1))⁻¹)
    ((Complex.differentiable_one_div_Gamma.comp (differentiable_id.sub_const 1)).continuous.continuousOn)
  obtain ⟨C, hC⟩ := (isCompact_closedBall s₀ 1).exists_bound_of_continuousOn
    (f := fun s : ℂ => ∑ j ∈ Finset.range N, ‖hasseTerm s j‖)
    ((continuous_finsetSum _ (fun j _ => (hasse_diff j).continuous.norm)).continuousOn)
  refine ⟨1 / 2, by norm_num, fun n => if n < N then C else
    M * ((II c₁ n + II c₂ n) / ((n : ℝ) + 1)), ?_, ?_⟩
  · rw [← summable_nat_add_iff N]
    have h1 := summable_I c₁ N (by omega) hc₁
    have h2 := summable_I c₂ N (by omega) (by simp only [c₁, c₂] at hc₁ ⊢; linarith)
    rw [← summable_nat_add_iff N] at h1 h2
    refine ((h1.add h2).mul_left M).congr (fun n => ?_)
    simp only [show ¬ (n + N < N) by omega, if_false]
    unfold II; ring
  · intro n s hs
    have hs1 : s ∈ Metric.closedBall s₀ 1 := by
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hs; linarith
    have hre : |s.re - s₀.re| < 1 / 2 := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have := Complex.abs_re_le_norm (s - s₀)
      simp at this; linarith
    rw [abs_lt] at hre
    show _ ≤ if n < N then C else _
    split_ifs with hn
    · have := hC s hs1
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun j _ => norm_nonneg _))] at this
      exact (Finset.single_le_sum (f := fun j => ‖hasseTerm s j‖) (fun j _ => norm_nonneg _)
        (Finset.mem_range.2 hn)).trans this
    · push Not at hn
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hsre : (s - 1).re = s.re - 1 := by simp
      refine (hasse_bound s n (by rw [hsre]; simp only [c₁] at hc₁; linarith)).trans ?_
      have hMs : ‖(Gamma (s - 1))⁻¹‖ ≤ M := hM s hs1
      have hII := II_mono (s - 1).re c₁ c₂ n (by rw [hsre]; simp only [c₁]; linarith)
        (by rw [hsre]; simp only [c₂]; linarith) (by linarith)
      have hpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
      have h0 : 0 ≤ II (s - 1).re n / ((n : ℝ) + 1) := div_nonneg (II_nonneg _ _) hpos.le
      calc ‖(Gamma (s - 1))⁻¹‖ * (II (s - 1).re n / ((n : ℝ) + 1))
          ≤ M * (II (s - 1).re n / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right hMs h0
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans hMs)
          exact div_le_div_of_nonneg_right hII hpos.le

lemma hasSum_w {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => w n t / ((n : ℝ) + 1))
      (t * Real.exp (-t) / (1 - Real.exp (-t))) := by
  obtain ⟨h0, _, _⟩ := one_sub_exp_bounds ht.le
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set y := 1 - Real.exp (-t) with hy
  have hy0 : 0 < y := by linarith
  have hylt : y < 1 := by have := Real.exp_pos (-t); linarith
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by rw [abs_of_nonneg h0]; exact hylt)
  have hlog : -Real.log (1 - y) = t := by
    rw [hy, sub_sub_cancel, Real.log_exp]; ring
  rw [hlog] at hs
  have := hs.mul_left (Real.exp (-t) / y)
  have key : (fun n : ℕ => w n t / ((n : ℝ) + 1)) =
      fun i : ℕ => Real.exp (-t) / y * (y ^ (i + 1) / ((i : ℝ) + 1)) := by
    funext n
    show Real.exp (-t) * y ^ n / ((n:ℝ)+1) = _
    field_simp; ring
  rw [key, show t * Real.exp (-t) / y = Real.exp (-t) / y * t by ring]
  exact this

lemma hasSum_exp {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => t * Real.exp (-(((k : ℝ) + 1) * t)))
      (t * Real.exp (-t) / (1 - Real.exp (-t))) := by
  have he0 := Real.exp_pos (-t)
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg := hasSum_geometric_of_lt_one he0.le he
  have := hg.mul_left (t * Real.exp (-t))
  have key : (fun k : ℕ => t * Real.exp (-(((k : ℝ) + 1) * t))) =
      fun i : ℕ => t * Real.exp (-t) * Real.exp (-t) ^ i := by
    funext k
    rw [show -(((k : ℝ) + 1) * t) = (-t) + (k : ℝ) * (-t) by ring, Real.exp_add,
      Real.exp_nat_mul]; ring
  rw [key, div_eq_mul_inv]
  exact this

lemma hasse_value_re (s : ℂ) (hs : 1 < s.re) :
    ∑' n : ℕ, hasseTerm s n = (s - 1) * riemannZeta s := by
  set a := s - 1 with ha_def
  have ha : 0 < a.re := by simp [a]; linarith
  have hsa : s = a + 1 := by simp [a]
  set F : ℕ → ℝ → ℂ := fun n t => (t : ℂ) ^ (a - 1) * (w n t : ℂ) / ((n : ℂ) + 1) with hF
  set G : ℕ → ℝ → ℂ := fun k t =>
    (t : ℂ) ^ (a - 1) * ((t : ℂ) * (Real.exp (-(((k : ℝ) + 1) * t)) : ℂ)) with hG
  -- step 1
  have h1 : ∀ n : ℕ, hasseTerm s n = (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), F n t := by
    intro n
    rw [hasse_eq, D_eq_R n a (by have := (n.cast_nonneg : (0:ℝ) ≤ n); linarith)]
    unfold R
    simp only [hF]
    rw [MeasureTheory.integral_div, mul_div_assoc]
  -- integrability of F
  have hFi : ∀ n, MeasureTheory.Integrable (F n) (MeasureTheory.volume.restrict (Ioi 0)) := by
    intro n
    exact (integ_tw (a - 1) n (by simp; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])).div_const _
  have hFn : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ = II a.re n / ((n : ℝ) + 1) := by
    intro n
    unfold II
    rw [← MeasureTheory.integral_div]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : (0:ℝ) < t := ht
    simp only [hF]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_real,
      Real.norm_of_nonneg (w_nonneg n ht'.le)]
    have : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]; simp
  have hFs : Summable (fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hFn]
    unfold II
    exact summable_I a.re 1 le_rfl (by push_cast; linarith)
  -- G
  have hGe : ∀ k : ℕ, ∀ t : ℝ, 0 < t → G k t =
      (t : ℂ) ^ ((a + 1) - 1) * Complex.exp (-((((k : ℝ) + 1 : ℝ) : ℂ) * (t : ℂ))) := by
    intro k t ht
    simp only [hG]
    rw [show (a + 1) - 1 = (a - 1) + 1 by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ht.ne'), Complex.cpow_one,
      Complex.ofReal_exp]
    push_cast; ring
  have hGnorm : ∀ k : ℕ, ∀ t : ℝ, 0 < t →
      ‖G k t‖ = t ^ ((a.re + 1) - 1) * Real.exp (-(((k : ℝ) + 1) * t)) := by
    intro k t ht
    simp only [hG]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      show (a.re + 1) - 1 = (a - 1).re + 1 by simp, Real.rpow_add ht, Real.rpow_one]
    ring
  have hGi : ∀ k, MeasureTheory.Integrable (G k) (MeasureTheory.volume.restrict (Ioi 0)) := by
    intro k
    refine integ_of_bound (c := a.re + 1) (K := 1) (by linarith) ?_ ?_
    · exact (contOn_cpow_Ioi _).mul
        ((Complex.continuous_ofReal.mul (Complex.continuous_ofReal.comp
          (by fun_prop))).continuousOn)
    · intro t ht
      rw [hGnorm k t ht, one_mul, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.2
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
  have hGint : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), ‖G k t‖ =
      (1 / ((k : ℝ) + 1)) ^ (a.re + 1) * Real.Gamma (a.re + 1) := by
    intro k
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact hGnorm k t ht
  have hGs : Summable (fun k => ∫ t in Ioi (0 : ℝ), ‖G k t‖) := by
    simp_rw [hGint]
    refine Summable.mul_right _ ((summable_shift_rpow (p := -(a.re + 1)) (by linarith)).congr
      (fun k => ?_))
    rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity)]
  have hGv : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), G k t =
      (1 / ((((k : ℝ) + 1 : ℝ)) : ℂ)) ^ (a + 1) * Gamma (a + 1) := by
    intro k
    rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi (by simp; linarith) (by positivity)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact hGe k t ht
  -- pointwise
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ∑' n, F n t = ∑' k, G k t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have e1 := ((Complex.hasSum_ofReal.2 (hasSum_w ht')).mul_left ((t : ℂ) ^ (a - 1)))
    have e2 := ((Complex.hasSum_ofReal.2 (hasSum_exp ht')).mul_left ((t : ℂ) ^ (a - 1)))
    rw [← e1.tsum_eq] at e2
    calc ∑' n, F n t = ∑' n : ℕ, (t : ℂ) ^ (a - 1) * ((w n t / ((n : ℝ) + 1) : ℝ) : ℂ) := by
          apply tsum_congr; intro n; simp only [hF]; push_cast; ring
      _ = _ := e2.tsum_eq.symm
      _ = ∑' k, G k t := by
          apply tsum_congr; intro k; simp only [hG]; push_cast; ring
  calc ∑' n : ℕ, hasseTerm s n = ∑' n : ℕ, (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), F n t :=
        tsum_congr h1
    _ = (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), ∑' n, F n t := by
        rw [tsum_mul_left, MeasureTheory.integral_tsum_of_summable_integral_norm hFi hFs]
    _ = (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), ∑' k, G k t := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt]
    _ = (Gamma a)⁻¹ * ∑' k : ℕ, (1 / ((((k : ℝ) + 1 : ℝ)) : ℂ)) ^ (a + 1) * Gamma (a + 1) := by
        rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hGi hGs]
        simp_rw [hGv]
    _ = (s - 1) * riemannZeta s := by
        rw [tsum_mul_right, hsa, zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [← hsa]; exact hs)]
        have hG0 : Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
        have ha0 : a ≠ 0 := by intro h; rw [h] at ha; simp at ha
        rw [Complex.Gamma_add_one a ha0]
        have : ∑' k : ℕ, (1 / ((((k : ℝ) + 1 : ℝ)) : ℂ)) ^ (a + 1) =
            ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (a + 1) := by
          apply tsum_congr; intro k
          rw [one_div_cpow' _ (by positivity), Complex.cpow_neg, one_div]; push_cast; rfl
        rw [this, add_sub_cancel_right]
        field_simp

lemma hasse_part (s : ℂ) (hs1 : s ≠ 1) :
    riemannZeta s = (∑' n : ℕ, hasseTerm s n) / (s - 1) := by
  symm
  have hd : DifferentiableOn ℂ (fun z => ∑' n : ℕ, hasseTerm z n) univ :=
    differentiableOn_tsum_local isOpen_univ (fun n => (hasse_diff n).differentiableOn)
      (fun s₀ _ => hasse_local s₀)
  refine zeta_ext (c := min (s.re - 1) (-1))
    (G := fun z => (∑' n : ℕ, hasseTerm z n) / (z - 1)) (by simp) ?_ ?_ s
    (by have := min_le_left (s.re - 1) (-1); linarith) hs1
  · intro z hz
    exact ((hd z (mem_univ z)).differentiableAt Filter.univ_mem).differentiableWithinAt.div
      ((differentiableAt_id.sub_const 1).differentiableWithinAt) (sub_ne_zero.2 hz.2)
  · intro z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    rw [hasse_value_re z hz]
    field_simp [sub_ne_zero.2 hz1]

end OMA.S_mo_192124

theorem OMA.solution : type_of% @OMA.S_mo_192124.main := by
  refine ⟨fun s hs hs1 => ⟨OMA.S_mo_192124.summable_sym s hs, OMA.S_mo_192124.summable_trap s hs,
    OMA.S_mo_192124.sym_part s hs hs1, OMA.S_mo_192124.trap_part s hs hs1⟩,
    fun s hs1 => ⟨OMA.S_mo_192124.summable_hasse s, OMA.S_mo_192124.hasse_part s hs1⟩⟩
