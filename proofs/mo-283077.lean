import OMAStatements.S_mo_283077

-- Problem: Nonvanishing energy derivative for Schroedinger endpoint values with even periodic potential
-- Upstream: statements/mo-283077.lean (declaration OMA.S_mo_283077.main)
-- Credit: @oddscope11


open Set Filter Topology MeasureTheory

namespace OMA.K283077

open OMA.S_mo_283077

theorem symm {V : ℝ → ℝ} (hper : Function.Periodic V 1)
    (hs : ∀ x ∈ Set.Ioo (0 : ℝ) (1/2), V (x+1/2) = V (1/2-x)) (s : ℝ) : V (1 - s) = V s := by
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 → V (1 - t) = V t := by
    intro t h0 h1
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, sub_zero]
      have := hper 0
      rwa [zero_add] at this
    · rcases lt_trichotomy t (1/2) with h2 | h2 | h2
      · have := hs (1/2 - t) ⟨by linarith, by linarith⟩
        rw [show 1/2 - t + 1/2 = 1 - t by ring, show 1/2 - (1/2 - t) = t by ring] at this
        exact this
      · rw [h2]; norm_num
      · have := hs (t - 1/2) ⟨by linarith, by linarith⟩
        rw [show t - 1/2 + 1/2 = t by ring, show 1/2 - (t - 1/2) = 1 - t by ring] at this
        exact this.symm
  have hn : ∀ (n : ℤ) (x : ℝ), V (x + n) = V x := fun n x => by
    have := hper.int_mul n x
    rwa [mul_one] at this
  have e1 : V s = V (Int.fract s) := by
    conv_lhs => rw [← Int.fract_add_floor s]
    exact hn _ _
  have e2 : V (1 - s) = V (1 - Int.fract s) := by
    have : 1 - s = (1 - Int.fract s) + ((-⌊s⌋ : ℤ) : ℝ) := by
      push_cast; unfold Int.fract; ring
    rw [this, hn]
  rw [e1, e2]
  exact key _ (Int.fract_nonneg s) (Int.fract_lt_one s)

theorem reflect {V : ℝ → ℝ} (hV : ∀ s, V (1 - s) = V s) {E : ℝ} {y z : ℝ → ℝ}
    (h : ∀ x, SolvesAt V E y z x) (x : ℝ) : SolvesAt V E (fun s => y (1 - s)) (fun s => -z (1 - s)) x := by
  have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  refine ⟨?_, ?_⟩
  · exact ((h (1 - x)).1.comp x hd).congr_deriv (by ring)
  · refine (((h (1 - x)).2.comp x hd).neg).congr_deriv ?_
    rw [hV]; ring

theorem lin {V : ℝ → ℝ} {E : ℝ} {y z y' z' : ℝ → ℝ} (h : ∀ x, SolvesAt V E y z x)
    (h' : ∀ x, SolvesAt V E y' z' x) (α : ℝ) (x : ℝ) :
    SolvesAt V E (fun s => y s + α * y' s) (fun s => z s + α * z' s) x :=
  ⟨(h x).1.add ((h' x).1.const_mul α), ((h x).2.add ((h' x).2.const_mul α)).congr_deriv (by ring)⟩

theorem wronskian {V : ℝ → ℝ} {E E' : ℝ} {p p' q q' : ℝ → ℝ} (hp : ∀ x, SolvesAt V E' p p' x)
    (hq : ∀ x, SolvesAt V E q q' x) (x : ℝ) :
    HasDerivAt (fun s => p s * q' s - p' s * q s) ((E' - E) * (p x * q x)) x :=
  (((hp x).1.mul (hq x).2).sub ((hp x).2.mul (hq x).1)).congr_deriv (by ring)

theorem wronskian_const {V : ℝ → ℝ} {E : ℝ} {p p' q q' : ℝ → ℝ} (hp : ∀ x, SolvesAt V E p p' x)
    (hq : ∀ x, SolvesAt V E q q' x) (x : ℝ) :
    p x * q' x - p' x * q x = p 0 * q' 0 - p' 0 * q 0 := by
  refine is_const_of_deriv_eq_zero (f := fun s => p s * q' s - p' s * q s)
    (fun x => (wronskian hp hq x).differentiableAt) (fun x => ?_) x 0
  rw [(wronskian hp hq x).deriv]; ring

theorem cont {V : ℝ → ℝ} {E : ℝ} {y z : ℝ → ℝ} (h : ∀ x, SolvesAt V E y z x) : Continuous y :=
  continuous_iff_continuousAt.2 fun x => (h x).1.continuousAt

theorem cont' {V : ℝ → ℝ} {E : ℝ} {y z : ℝ → ℝ} (h : ∀ x, SolvesAt V E y z x) : Continuous z :=
  continuous_iff_continuousAt.2 fun x => (h x).2.continuousAt

theorem wronskian_int {V : ℝ → ℝ} {E E' : ℝ} {p p' q q' : ℝ → ℝ} (hp : ∀ x, SolvesAt V E' p p' x)
    (hq : ∀ x, SolvesAt V E q q' x) :
    (p 1 * q' 1 - p' 1 * q 1) - (p 0 * q' 0 - p' 0 * q 0) = (E' - E) * ∫ s in (0:ℝ)..1, p s * q s := by
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => p s * q' s - p' s * q s)
    (fun x _ => wronskian hp hq x) ?_).symm
  exact (continuous_const.mul ((cont hp).mul (cont hq))).intervalIntegrable _ _

/-- Continuity in the energy, through Gronwall. -/
theorem close {V : ℝ → ℝ} (hVc : Continuous V) {E : ℝ} {u w : ℝ → ℝ → ℝ}
    (h : ∀ e x, SolvesAt V e (u e) (w e) x) (h0 : ∀ e, u e 0 = u E 0) (h0' : ∀ e, w e 0 = w E 0) :
    ∃ C, 0 ≤ C ∧ ∀ e, |e - E| ≤ 1 → ∀ s ∈ Icc (0:ℝ) 1, |u e s - u E s| ≤ C * |e - E| := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hVc.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (cont (h E)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set K : ℝ := 1 + B + |E| + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨M / K * (Real.exp K - 1), ?_, fun e he s hs => ?_⟩
  · have : 1 ≤ Real.exp K := Real.one_le_exp hK0.le
    have : 0 ≤ Real.exp K - 1 := by linarith
    positivity
  · let f : ℝ → ℝ × ℝ := fun t => (u e t - u E t, w e t - w E t)
    let f' : ℝ → ℝ × ℝ := fun t => (w e t - w E t, (V t - e) * u e t - (V t - E) * u E t)
    have hf : ∀ t, HasDerivAt f (f' t) t := fun t =>
      ((h e t).1.sub (h E t).1).prodMk ((h e t).2.sub (h E t).2)
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0) (K := K)
      (ε := M * |e - E|) (a := 0) (b := 1)
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
      (by simp [f, h0 e, h0' e]) (fun t ht => ?_) s hs
    · have h1 : |u e s - u E s| ≤ ‖f s‖ := by
        rw [← Real.norm_eq_abs]; exact norm_fst_le (f s)
      refine h1.trans (hG.trans ?_)
      rw [gronwallBound_of_K_ne_0 hK0.ne', sub_zero]
      show 0 * Real.exp (K * s) + M * |e - E| / K * (Real.exp (K * s) - 1) ≤ _
      rw [zero_mul, zero_add]
      have h2 : Real.exp (K * s) ≤ Real.exp K := Real.exp_le_exp.2 (by nlinarith [hs.2])
      have h3 : 0 ≤ M * |e - E| / K := by positivity
      calc M * |e - E| / K * (Real.exp (K * s) - 1) ≤ M * |e - E| / K * (Real.exp K - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) h3
        _ = M / K * (Real.exp K - 1) * |e - E| := by ring
    · have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have a1 : |u e t - u E t| ≤ ‖f t‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (f t)
      have a2 : |w e t - w E t| ≤ ‖f t‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le (f t)
      have hV1 : |V t| ≤ B := by have := hB t htI; rwa [Real.norm_eq_abs] at this
      have hu1 : |u E t| ≤ M := by have := hM t htI; rwa [Real.norm_eq_abs] at this
      have he1 : |e| ≤ |E| + 1 := by
        have : |e| ≤ |e - E| + |E| := by
          have := abs_add_le (e - E) E
          rwa [sub_add_cancel] at this
        linarith
      have hVe : |V t - e| ≤ B + |E| + 1 := by
        have := abs_sub (V t) e
        linarith
      have hn : 0 ≤ ‖f t‖ := norm_nonneg _
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · show ‖w e t - w E t‖ ≤ _
        rw [Real.norm_eq_abs]
        have : ‖f t‖ ≤ K * ‖f t‖ := by
          have : 1 ≤ K := by rw [hK]; have := abs_nonneg E; linarith
          nlinarith
        have : 0 ≤ M * |e - E| := by positivity
        linarith
      · show ‖(V t - e) * u e t - (V t - E) * u E t‖ ≤ _
        rw [Real.norm_eq_abs]
        have e1 : (V t - e) * u e t - (V t - E) * u E t =
            (V t - e) * (u e t - u E t) + -((e - E) * u E t) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul]
        have b1 : |V t - e| * |u e t - u E t| ≤ K * ‖f t‖ :=
          mul_le_mul (by rw [hK]; linarith) a1 (abs_nonneg _) hK0.le
        have b2 : |e - E| * |u E t| ≤ M * |e - E| := by
          rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)
        linarith

theorem final : type_of% @OMA.S_mo_283077.main := by
  intro V hVc hper hsym y₁ z₁ y₂ z₂ h1 h2 hi α E hF
  have hV := symm hper hsym
  obtain ⟨i1, i2, i3, i4⟩ := hi E
  -- abbreviations
  set b := y₂ E 1 with hb
  set c := y₁ E 1 with hc
  set d := z₁ E 1 with hd
  -- reflected solutions
  have r1 := reflect hV (h1 E)
  have r2 := reflect hV (h2 E)
  have w12 : ∀ s, y₁ E s * z₂ E s - z₁ E s * y₂ E s = 1 := fun s => by
    rw [wronskian_const (h1 E) (h2 E) s, i1, i2, i3, i4]; ring
  have hc2 : z₂ E 1 = c := by
    have := wronskian_const (h1 E) r2 1
    simp only [sub_self, sub_zero, i1, i2, i3, i4] at this
    linarith
  have hdet : c ^ 2 - b * d = 1 := by
    have := w12 1
    rw [hc2] at this
    rw [← this, hb, hc, hd]; ring
  have e2 : ∀ s, y₂ E (1 - s) = b * y₁ E s - c * y₂ E s := by
    intro s
    have a1 := wronskian_const (h1 E) r2 s
    have a2 := wronskian_const (h2 E) r2 s
    simp only [sub_zero, i1, i2, i3, i4, hc2] at a1 a2
    have a3 := w12 s
    rw [← hb] at a1 a2
    linear_combination (-(y₂ E (1 - s))) * a3 + y₂ E s * a1 - y₁ E s * a2
  have e1 : ∀ s, y₁ E (1 - s) = c * y₁ E s - d * y₂ E s := by
    intro s
    have a1 := wronskian_const (h1 E) r1 s
    have a2 := wronskian_const (h2 E) r1 s
    simp only [sub_zero, i1, i2, i3, i4] at a1 a2
    have a3 := w12 s
    rw [← hc, ← hd] at a1 a2
    linear_combination (-(y₁ E (1 - s))) * a3 + y₂ E s * a1 - y₁ E s * a2
  -- the perturbed function
  let u : ℝ → ℝ → ℝ := fun e s => y₁ e s + α * y₂ e s
  let w : ℝ → ℝ → ℝ := fun e s => z₁ e s + α * z₂ e s
  have hu : ∀ e x, SolvesAt V e (u e) (w e) x := fun e => lin (h1 e) (h2 e) α
  have hu0 : ∀ e, u e 0 = 1 := fun e => by simp [u, (hi e).1, (hi e).2.2.1]
  have hw0 : ∀ e, w e 0 = α := fun e => by simp [w, (hi e).2.1, (hi e).2.2.2]
  have hI : ∀ e, u e 1 - (c + α * b) = -(e - E) * ∫ s in (0:ℝ)..1, u e s * y₂ E (1 - s) := by
    intro e
    have := wronskian_int (hu e) r2
    simp only [sub_self, sub_zero, i3, i4, hu0, hw0, hc2] at this
    rw [← hb] at this
    linear_combination -this
  set J := ∫ s in (0:ℝ)..1, u E s * y₂ E (1 - s) with hJ
  have hFE : u E 1 = c + α * b := rfl
  obtain ⟨C, hC0, hC⟩ := close hVc hu (fun e => (hu0 e).trans (hu0 E).symm) (fun e => (hw0 e).trans (hw0 E).symm)
  have hc2c : Continuous fun s => y₂ E (1 - s) := cont r2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc2c.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hder : HasDerivAt (fun e => y₁ e 1 + α * y₂ e 1) (-J) E := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hsl : ∀ e, e ≠ E → slope (fun e => y₁ e 1 + α * y₂ e 1) E e =
        -∫ s in (0:ℝ)..1, u e s * y₂ E (1 - s) := by
      intro e he
      have h3 : e - E ≠ 0 := sub_ne_zero.2 he
      rw [slope_def_field, div_eq_iff h3]
      have h4 := hI e
      have : y₁ e 1 + α * y₂ e 1 - (y₁ E 1 + α * y₂ E 1) = u e 1 - u E 1 := rfl
      rw [this, hFE, h4]; ring
    have hlim : Tendsto (fun e => -∫ s in (0:ℝ)..1, u e s * y₂ E (1 - s)) (𝓝[≠] E) (𝓝 (-J)) := by
      refine Tendsto.neg ?_
      rw [tendsto_iff_dist_tendsto_zero]
      have hz : Tendsto (fun e => C * M * |e - E|) (𝓝[≠] E) (𝓝 0) := by
        have : Tendsto (fun e => C * M * |e - E|) (𝓝 E) (𝓝 (C * M * |E - E|)) := by
          have hc : Continuous fun e : ℝ => C * M * |e - E| := by fun_prop
          exact hc.tendsto E
        rw [sub_self, abs_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
      have hnear : ∀ᶠ e in 𝓝[≠] E, |e - E| ≤ 1 := by
        refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [Metric.ball_mem_nhds E one_pos] with e he
        have : dist e E < 1 := he
        rw [Real.dist_eq] at this; exact this.le
      filter_upwards [hnear] with e he
      have hi1 : IntervalIntegrable (fun s => u e s * y₂ E (1 - s)) volume 0 1 :=
        ((cont (hu e)).mul hc2c).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => u E s * y₂ E (1 - s)) volume 0 1 :=
        ((cont (hu E)).mul hc2c).intervalIntegrable _ _
      rw [Real.dist_eq, hJ, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := C * M * |e - E|)
        (f := fun s => u e s * y₂ E (1 - s) - u E s * y₂ E (1 - s)) (fun s hs => ?_)
      · simpa using this
      · rw [uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
        rw [← sub_mul, norm_mul, Real.norm_eq_abs]
        have := mul_le_mul (hC e he s hs') (hM s hs') (norm_nonneg _) (by positivity)
        linarith
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (hsl e he).symm
  rw [hder.deriv]
  -- the definite quadratic form
  have hF2 : 0 < 1 - (c + α * b) ^ 2 := by
    have := abs_lt.1 hF
    nlinarith [this.1, this.2]
  have hJ' : J = ∫ s in (0:ℝ)..1, u E (1 - s) * y₂ E s := by
    have := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
      (fun s => u E (1 - s) * y₂ E s) 1
    simp only [sub_sub_cancel, sub_self, sub_zero] at this
    rw [hJ, this]
  have hcu := cont (hu E)
  have hcy := cont (h2 E)
  have hcu1 : Continuous fun s => u E (1 - s) := hcu.comp (by fun_prop)
  have hsum : 2 * b * J = ∫ s in (0:ℝ)..1, (b ^ 2 * u E s ^ 2 + (1 - (c + α * b) ^ 2) * y₂ E s ^ 2) := by
    have : 2 * b * J = b * (J + J) := by ring
    rw [this]
    conv_lhs => rw [hJ]; enter [2, 2]; rw [← hJ, hJ']
    have hi1 : IntervalIntegrable (fun s => u E s * y₂ E (1 - s)) volume 0 1 :=
      (hcu.mul hc2c).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => u E (1 - s) * y₂ E s) volume 0 1 :=
      (hcu1.mul hcy).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show b * (u E s * y₂ E (1 - s) + u E (1 - s) * y₂ E s) = _
    have hu1 : u E (1 - s) = c * y₁ E s - d * y₂ E s + α * (b * y₁ E s - c * y₂ E s) := by
      show y₁ E (1 - s) + α * y₂ E (1 - s) = _
      rw [e1, e2]
    rw [hu1, e2]
    show b * ((y₁ E s + α * y₂ E s) * (b * y₁ E s - c * y₂ E s) + _) = b ^ 2 * (y₁ E s + α * y₂ E s) ^ 2 + _
    linear_combination (y₂ E s) ^ 2 * hdet
  have hpos : 0 < ∫ s in (0:ℝ)..1, (b ^ 2 * u E s ^ 2 + (1 - (c + α * b) ^ 2) * y₂ E s ^ 2) := by
    have hne : ∃ t ∈ Icc (0:ℝ) 1, y₂ E t ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hd0 : HasDerivWithinAt (y₂ E) (z₂ E 0) (Icc 0 1) 0 := (h2 E 0).1.hasDerivWithinAt
      have hd1 : HasDerivWithinAt (y₂ E) 0 (Icc 0 1) 0 :=
        (hasDerivWithinAt_const (0:ℝ) (Icc 0 1) (0:ℝ)).congr (fun t ht => hcon t ht) (hcon 0 ⟨le_rfl, zero_le_one⟩)
      have := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hd0 hd1
      rw [i4] at this
      exact one_ne_zero this
    obtain ⟨t, ht, hty⟩ := hne
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨t, ht, ?_⟩
    · exact (by fun_prop : Continuous fun s => b ^ 2 * u E s ^ 2 + (1 - (c + α * b) ^ 2) * y₂ E s ^ 2).continuousOn
    · intro s _; positivity
    · have : 0 < y₂ E t ^ 2 := by positivity
      positivity
  intro h0
  have hJ0 : J = 0 := by linarith
  rw [hJ0, mul_zero] at hsum
  linarith

end OMA.K283077

theorem OMA.solution : type_of% @OMA.S_mo_283077.main := OMA.K283077.final
