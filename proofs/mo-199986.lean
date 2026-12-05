import OMAStatements.S_mo_199986


open Complex Filter Topology
open OMA.S_mo_199986

namespace OMA.MO199986


private noncomputable def outer (s x : ℂ) : ℂ :=
  (1 + x) ^ (-s) - (1 - x) ^ (1 - s)

private theorem outer_deriv (s : ℂ) : HasDerivAt (outer s) (1 - 2 * s) 0 := by
  have ha : HasDerivAt (fun x : ℂ => 1 + x) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add 1
  have hb : HasDerivAt (fun x : ℂ => 1 - x) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have hA : HasDerivAt (fun x : ℂ => (1 + x) ^ (-s)) (-s) 0 := by
    simpa using ha.cpow_const (c := -s) (by simp [Complex.slitPlane])
  have hB : HasDerivAt (fun x : ℂ => (1 - x) ^ (1 - s)) (-(1 - s)) 0 := by
    simpa using hb.cpow_const (c := 1 - s) (by simp [Complex.slitPlane])
  have h := hA.sub hB
  rw [show -s - -(1 - s) = 1 - 2 * s by ring] at h
  exact h

private theorem inv_nat_limit :
    Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [one_div] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))
  · filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    simpa using hn

private theorem cpow_factor (n : ℕ) (hn : 1 < n) (s c : ℂ) :
    (n : ℂ) ^ s * summand s c n = (n : ℂ) * outer s (n : ℂ)⁻¹ - c := by
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hplus : (n : ℂ) * ((1 : ℂ) + (n : ℂ)⁻¹) = (n : ℂ) + 1 := by
    field_simp
  have hminus : (n : ℂ) * ((1 : ℂ) - (n : ℂ)⁻¹) = (n : ℂ) - 1 := by
    field_simp
  have hl (r : ℂ) : ((n : ℂ) + 1) ^ r =
      (n : ℂ) ^ r * (1 + (n : ℂ)⁻¹) ^ r := by
    conv_lhs => rw [← hplus]
    rw [← Complex.ofReal_natCast n]
    simpa only [ofReal_add, ofReal_sub, ofReal_one, ofReal_inv] using
      Complex.mul_cpow_ofReal_nonneg (a := (n : ℝ)) (by positivity)
      (show 0 ≤ (1 : ℝ) + (n : ℝ)⁻¹ by positivity) r
  have hr (r : ℂ) : ((n : ℂ) - 1) ^ r =
      (n : ℂ) ^ r * (1 - (n : ℂ)⁻¹) ^ r := by
    conv_lhs => rw [← hminus]
    rw [← Complex.ofReal_natCast n]
    simpa only [ofReal_add, ofReal_sub, ofReal_one, ofReal_inv] using
      Complex.mul_cpow_ofReal_nonneg (a := (n : ℝ)) (by positivity)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)) r
  have hnz : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h0)
  have hnp : (n : ℂ) ^ s * (n : ℂ) ^ (1 - s) = n := by
    rw [← Complex.cpow_add _ _ h0, show s + (1 - s) = 1 by ring, Complex.cpow_one]
  rw [summand, outer, hr, Complex.cpow_neg, hl, mul_sub, mul_sub, mul_sub]
  have hcancel (z : ℂ) : (n : ℂ) ^ s * (z / (n : ℂ) ^ s) = z := by
    field_simp
  rw [hcancel, div_mul_eq_div_div_swap, hcancel, ← mul_assoc, hnp, div_eq_mul_inv]
  ring

theorem coefficient_limit (s c : ℂ) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ s * summand s c n) atTop (𝓝 (1 - 2 * s - c)) := by
  have h := ((outer_deriv s).tendsto_slope_zero.comp inv_nat_limit).sub_const c
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  rw [cpow_factor n hn]
  simp [outer]

end OMA.MO199986

open Filter Topology Asymptotics Complex

namespace OMA.MO199986

private theorem analytic_remainder {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f 0) (hd : HasDerivAt f a 0) :
    (fun x => f x - f 0 - a * x) =O[𝓝 0] fun x => ‖x‖ ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  have h := hp.isBigO_image_sub_norm_mul_norm_sub.comp_tendsto
    (show Tendsto (fun x : ℂ => (x, (0 : ℂ))) (𝓝 0) (𝓝 (0, 0)) from
      tendsto_id.prodMk_nhds tendsto_const_nhds)
  have he (x : ℂ) : p 1 (fun _ => x) = a * x := by
    have hu := hp.hasFDerivAt.unique hd.hasFDerivAt
    have hh := DFunLike.congr_fun hu x
    simpa [smul_eq_mul, mul_comm] using hh
  simpa [Function.comp_def, he, pow_two] using h

private theorem outer_analytic (s : ℂ) : AnalyticAt ℂ (outer s) 0 := by
  have ha : AnalyticAt ℂ (fun x : ℂ => 1 + x) 0 := analyticAt_const.add analyticAt_id
  have hb : AnalyticAt ℂ (fun x : ℂ => 1 - x) 0 := analyticAt_const.sub analyticAt_id
  exact (ha.cpow analyticAt_const (by simp [Complex.slitPlane])).sub
    (hb.cpow analyticAt_const (by simp [Complex.slitPlane]))

private theorem summable_quadratic {s a : ℂ} (hs : 0 < s.re) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hd : HasDerivAt f a 0) (g : ℕ → ℂ)
    (hrep : ∀ n : ℕ, 1 < n → (n : ℂ)^s * g n =
      n * (f (n : ℂ)⁻¹ - f 0 - a * (n : ℂ)⁻¹)) :
    Summable g := by
  have h := (analytic_remainder hf hd).comp_tendsto
    (inv_nat_limit.mono_right nhdsWithin_le_nhds)
  have hpow : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply summable_of_isBigO_nat' hpow
  obtain ⟨C, _, hC⟩ := h.exists_nonneg
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.bound, eventually_gt_atTop (1 : ℕ)] with n hCn hn
  have hnR : (0 : ℝ) < n := by positivity
  have hm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
    exact Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hn) s
  have hidentity := hrep n hn
  have hnorm := congrArg norm hidentity
  simp only [norm_mul, hm, Complex.norm_natCast] at hnorm
  simp only [Function.comp_apply, Real.norm_eq_abs] at hCn
  rw [abs_of_nonneg (sq_nonneg (‖(n : ℂ)⁻¹‖))] at hCn
  change ‖f (n : ℂ)⁻¹ - f 0 - a * (n : ℂ)⁻¹‖ ≤
    C * ‖(n : ℂ)⁻¹‖ ^ 2 at hCn
  have hbound := mul_le_mul_of_nonneg_left hCn hnR.le
  rw [← hnorm, norm_inv, Complex.norm_natCast] at hbound
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnR.le _)]
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hnR s.re)
  calc
    (n : ℝ) ^ s.re * ‖g n‖ ≤
        n * (C * ((n : ℝ)⁻¹) ^ 2) := hbound
    _ = (n : ℝ) ^ s.re * (C * (n : ℝ) ^ (-s.re - 1)) := by
      rw [mul_comm ((n : ℝ) ^ s.re)]
      rw [mul_assoc C, ← Real.rpow_add hnR, show -s.re - 1 + s.re = -1 by ring, Real.rpow_neg_one]
      field_simp

private theorem summable_balanced {s : ℂ} (hs : 0 < s.re) :
    Summable (summand s (1 - 2 * s)) := by
  apply summable_quadratic hs (outer_analytic s) (outer_deriv s)
  intro n hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  rw [cpow_factor n hn]
  have hh : (n : ℂ) * (n : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hnC
  have hzero : outer s 0 = 0 := by simp [outer]
  rw [hzero, sub_zero, mul_sub, mul_left_comm (n : ℂ), hh, mul_one]

end OMA.MO199986

open Filter Topology Complex
open scoped BigOperators

namespace OMA.MO199986

private noncomputable def forward (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1) ^ (1 - s) - (n : ℂ) ^ (1 - s)

private theorem summable_forward_error {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => forward s n - (1 - s) / (n : ℂ) ^ s) := by
  let f : ℂ → ℂ := fun x => (1 + x) ^ (1 - s)
  have ha : AnalyticAt ℂ (fun x : ℂ => 1 + x) 0 := analyticAt_const.add analyticAt_id
  have hf : AnalyticAt ℂ f 0 :=
    ha.cpow analyticAt_const (by simp [Complex.slitPlane])
  have hh : HasDerivAt (fun x : ℂ => 1 + x) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add 1
  have hd : HasDerivAt f (1 - s) 0 := by
    simpa [f] using hh.cpow_const (c := 1 - s) (by simp [Complex.slitPlane])
  apply summable_quadratic hs hf hd
  intro n hn
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  have hz : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have hmul : (n : ℂ) * (1 + (n : ℂ)⁻¹) = (n : ℂ) + 1 := by field_simp
  have hl : ((n : ℂ) + 1) ^ (1 - s) =
      (n : ℂ) ^ (1 - s) * (1 + (n : ℂ)⁻¹) ^ (1 - s) := by
    conv_lhs => rw [← hmul]
    rw [← Complex.ofReal_natCast n]
    simpa only [ofReal_add, ofReal_sub, ofReal_one, ofReal_inv] using
      Complex.mul_cpow_ofReal_nonneg (a := (n : ℝ)) (b := 1 + (n : ℝ)⁻¹)
        (by positivity) (by positivity) (1 - s)
  have hnp : (n : ℂ) ^ s * (n : ℂ) ^ (1 - s) = n := by
    rw [← Complex.cpow_add _ _ hz, show s + (1 - s) = 1 by ring, Complex.cpow_one]
  have hcancel : (n : ℂ) ^ s * ((1 - s) / (n : ℂ) ^ s) = 1 - s := by
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hz)]
  have hcc : (n : ℂ) * ((1 - s) * (n : ℂ)⁻¹) = 1 - s := by field_simp
  simp only [forward, f, add_zero, one_cpow, hl, mul_sub]
  rw [← mul_assoc, hnp, hcancel, hcc, mul_one]

private theorem not_summable_forward {s : ℂ} (hs : s.re < 1) :
    ¬ Summable (forward s) := by
  intro h
  have ht := h.hasSum.tendsto_sum_nat
  have he (n : ℕ) : (∑ k ∈ Finset.range n, forward s k) =
      (n : ℂ) ^ (1 - s) - (0 : ℂ) ^ (1 - s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, forward, Nat.cast_succ]
      ring
  simp_rw [he] at ht
  have ht' := ht.add_const ((0 : ℂ) ^ (1 - s))
  have htop : Tendsto (fun n : ℕ => ‖(n : ℂ) ^ (1 - s)‖) atTop atTop := by
    apply ((tendsto_rpow_atTop (show 0 < (1 - s).re from by simpa using hs)).comp
      tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (Complex.norm_natCast_cpow_of_pos hn _).symm
  have hfinite : Tendsto (fun n : ℕ => ‖(n : ℂ) ^ (1 - s)‖) atTop
      (𝓝 ‖(∑' n, forward s n) + (0 : ℂ) ^ (1 - s)‖) := by
    simpa only [sub_add_cancel] using ht'.norm
  exact not_tendsto_nhds_of_tendsto_atTop htop _ hfinite

theorem summable_iff_balanced {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (c : ℂ) :
    Summable (summand s c) ↔ c = 1 - 2 * s := by
  refine ⟨fun h => ?_, fun hc => hc ▸ summable_balanced hs⟩
  by_contra hc
  have hd := (summable_balanced hs).sub h
  have he (n : ℕ) : summand s (1 - 2 * s) n - summand s c n =
      (c - (1 - 2 * s)) * ((n : ℂ) ^ s)⁻¹ := by
    simp only [summand, div_eq_mul_inv]
    ring
  simp_rw [he] at hd
  have hu : Summable (fun n : ℕ => ((n : ℂ) ^ s)⁻¹) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_mul] using
      hd.mul_left (c - (1 - 2 * s))⁻¹
  have hforward := (summable_forward_error hs).add (hu.mul_left (1 - s))
  apply not_summable_forward hs'
  simpa only [div_eq_mul_inv, sub_add_cancel] using hforward

end OMA.MO199986

open OMA.MO199986 in
theorem OMA.solution : type_of% @OMA.S_mo_199986.main := by
  intro s h₀ h₁ c
  constructor
  · exact (coefficient_limit s c).comp (tendsto_add_atTop_nat 1)
  · rw [summable_nat_add_iff 1]
    exact summable_iff_balanced h₀ h₁ c
