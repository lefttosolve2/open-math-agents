import OMAStatements.S_mo_431528

open Complex MeasureTheory
open scoped Interval ENNReal ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_431528.main := by
  classical
  intro k t₀ m _ hm
  dsimp only
  let q := Real.exp (-|t₀.im|)
  let R := Real.exp (max 0 (-t₀.im))
  let ρ := Real.exp (-t₀.im)
  let d := k.natAbs
  let s : ℝ := (m : ℝ) / 2
  let a : ℂ := s
  let u (x : ℝ) := Complex.exp ((x : ℂ) * I)
  let mode (j : ℤ) (x : ℝ) := Complex.exp ((j : ℂ) * (x : ℂ) * I)
  have hq : 0 < q := Real.exp_pos _
  have hρ : 0 < ρ := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (abs_pos.mpr hm))
  have hu_norm (x : ℝ) : ‖u x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  have hu_add (x y : ℝ) : u (x + y) = u x * u y := by
    simp [u, add_mul, Complex.exp_add]
  have hu_conj (x : ℝ) : conj (u x) = u (-x) := by
    unfold u
    rw [← Complex.exp_conj]
    simp
  have hcenter : Complex.exp (t₀ * I) = u t₀.re * (ρ : ℂ) := by
    rw [← Complex.re_add_im t₀]
    have h : ((t₀.re : ℂ) + (t₀.im : ℂ) * I) * I =
        (t₀.re : ℂ) * I + ↑(-t₀.im) := by
      push_cast
      rw [add_mul, mul_assoc, I_mul_I, mul_neg_one]
    rw [h, Complex.exp_add]
    simp [u, ρ]
  -- Rotate by the real part of the center and scale the radius into the unit disk.
  have hnorm (t : ℝ) :
      ‖u t - Complex.exp (t₀ * I)‖ = R * ‖1 - (q : ℂ) * u (t - t₀.re)‖ := by
    let v := u (t - t₀.re)
    have hv : ‖v‖ = 1 := hu_norm _
    have hvv : v * conj v = 1 := by
      rw [RCLike.mul_conj, hv]
      simp
    have hshift : u t = u t₀.re * v := by
      rw [← hu_add]
      congr 1
      ring
    rw [hcenter, hshift, ← mul_sub, norm_mul, hu_norm, one_mul]
    change ‖v - (ρ : ℂ)‖ = R * ‖1 - (q : ℂ) * v‖
    rcases lt_or_gt_of_ne hm with hb | hb
    · have hRρ : R = ρ := by dsimp [R, ρ]; rw [max_eq_right (by linarith)]
      have hqρ : q = ρ⁻¹ := by
        dsimp [q, ρ]
        rw [abs_of_neg hb, neg_neg, ← Real.exp_neg, neg_neg]
      rw [hRρ, hqρ]
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      have hfactor : v - (ρ : ℂ) = -(ρ : ℂ) * (1 - (↑(ρ⁻¹) : ℂ) * v) := by
        push_cast
        field_simp
        <;> ring
      rw [hfactor, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    · have hR₁ : R = 1 := by dsimp [R]; rw [max_eq_left (by linarith), Real.exp_zero]
      have hqρ : q = ρ := by dsimp [q, ρ]; rw [abs_of_pos hb]
      rw [hR₁, hqρ, one_mul]
      have hfactor : v - (ρ : ℂ) = v * conj (1 - (ρ : ℂ) * v) := by
        simp only [map_sub, map_one, map_mul, conj_ofReal, mul_sub, mul_one]
        rw [mul_left_comm, hvv, mul_one]
      conv_lhs => rw [hfactor, norm_mul, hv, one_mul, Complex.norm_conj]
  have hmode_integral (j : ℤ) :
      (∫ t : ℝ in 0..(2 * Real.pi), mode j t) = if j = 0 then ↑(2 * Real.pi) else 0 := by
    by_cases hj : j = 0
    · simp [hj, mode]
    · have hjc : (j : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hj) I_ne_zero
      have heq (x : ℝ) : mode j x = Complex.exp (((j : ℂ) * I) * x) := by
        unfold mode
        congr 1
        ring
      simp_rw [heq]
      rw [integral_exp_mul_complex hjc, if_neg hj]
      have hperiod : ((j : ℂ) * I) * ↑(2 * Real.pi) = (j : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        push_cast
        ring
      rw [hperiod, Complex.exp_int_mul_two_pi_mul_I]
      simp
  -- The complex binomial series and its conjugate give the denominator power.
  let c (n : ℕ) : ℂ := Ring.choose (a + n - 1) n
  let b (n : ℕ) : ℂ := c n * (q : ℂ) ^ n
  let A (n : ℕ) (x : ℝ) := b n * u x ^ n
  let z (x : ℝ) := (q : ℂ) * u x
  have hb_conj (n : ℕ) : conj (b n) = b n := by
    have hc : c n = ↑(Ring.choose (s + n - 1) n) := by
      simp [c, a, Complex.ofReal_choose]
    simp [b, hc]
  have hz_norm (x : ℝ) : ‖z x‖ = q := by
    simp [z, norm_mul, hu_norm, abs_of_pos hq]
  have hz_ball {w : ℂ} (hw : ‖w‖ = q) : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, hw]
    exact (ENNReal.ofReal_lt_one).mpr hq₁
  have hbin := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a
  have hb_sum : Summable (fun n ↦ ‖b n‖) := by
    have hball : (q : ℂ) ∈ Metric.eball (0 : ℂ) 1 :=
      hz_ball (by simp [abs_of_pos hq])
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, b] using
      (FormalMultilinearSeries.ofScalars ℂ c).summable_norm_apply
        (Metric.eball_subset_eball hbin.r_le hball)
  have hA (x : ℝ) : HasSum (fun n ↦ A n x) (1 / (1 - z x) ^ a) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero, z, mul_pow,
      ← mul_assoc, b, A, c] using hbin.hasSum_sub (hz_ball (hz_norm x))
  have hA_norm (n : ℕ) (x : ℝ) : ‖A n x‖ = ‖b n‖ := by
    simp [A, norm_mul, norm_pow, hu_norm]
  have hkernel (x : ℝ) :
      (1 / (1 - z x) ^ a) * conj (1 / (1 - z x) ^ a) =
        1 / (↑‖1 - z x‖ : ℂ) ^ m := by
    have hpow : (‖1 - z x‖ ^ s) ^ (2 : ℕ) = ‖1 - z x‖ ^ m := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      rw [show s * (↑(2 : ℕ) : ℝ) = (m : ℝ) by push_cast; dsimp [s]; ring]
      exact Real.rpow_natCast _ _
    rw [RCLike.mul_conj, norm_div, norm_one, Complex.norm_cpow_real]
    have hre : (1 / ‖1 - z x‖ ^ s) ^ (2 : ℕ) = 1 / ‖1 - z x‖ ^ m := by
      rw [one_div_pow, hpow]
    rw [RCLike.ofReal_eq_complex_ofReal]
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one] using
      congrArg Complex.ofReal hre
  let freq (p : ℕ × ℕ) : ℤ := k + p.1 - p.2
  let F (p : ℕ × ℕ) (t : ℝ) : ℂ := b p.1 * b p.2 * mode (freq p) (t - t₀.re)
  have hmode_norm (j : ℤ) (x : ℝ) : ‖mode j x‖ = 1 := by
    simpa only [mode, u, Complex.ofReal_mul, Complex.ofReal_intCast] using
      hu_norm ((j : ℝ) * x)
  have hterm (p : ℕ × ℕ) (x : ℝ) :
      mode k x * (A p.1 x * conj (A p.2 x)) =
        b p.1 * b p.2 * mode (freq p) x := by
    simp only [A, map_mul, map_pow, hb_conj, hu_conj]
    simp only [u, mode, ← Complex.exp_nat_mul]
    have he :
        Complex.exp ((k : ℂ) * (x : ℂ) * I) *
          (Complex.exp ((p.1 : ℂ) * ((x : ℂ) * I)) *
            Complex.exp ((p.2 : ℂ) * ((↑(-x) : ℂ) * I))) =
          Complex.exp ((freq p : ℂ) * (x : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [freq, Int.cast_sub, Int.cast_add, Int.cast_natCast, Complex.ofReal_neg]
      ring
    rw [← he]
    ring
  have hseries (t : ℝ) :
      mode k (t - t₀.re) / (↑‖1 - z (t - t₀.re)‖ : ℂ) ^ m =
        ∑' p : ℕ × ℕ, F p t := by
    let x := t - t₀.re
    have hsum : Summable (fun n ↦ ‖A n x‖) := by simpa only [hA_norm] using hb_sum
    have hsum' : Summable (fun n ↦ ‖conj (A n x)‖) := by
      simpa only [Complex.norm_conj] using hsum
    have hmul := tsum_mul_tsum_of_summable_norm hsum hsum'
    have hconj : HasSum (fun n ↦ conj (A n x)) (conj (1 / (1 - z x) ^ a)) :=
      Complex.hasSum_conj'.mpr (hA x)
    rw [(hA x).tsum_eq, hconj.tsum_eq, hkernel] at hmul
    change mode k x / (↑‖1 - z x‖ : ℂ) ^ m = _
    rw [div_eq_mul_one_div, hmul, ← tsum_mul_left]
    exact tsum_congr (fun p ↦ hterm p x)
  have hmode_add (j : ℤ) (x y : ℝ) : mode j (x + y) = mode j x * mode j y := by
    simp [mode, mul_add, add_mul, Complex.exp_add]
  have hF_cont (p : ℕ × ℕ) : Continuous (F p) := by
    unfold F mode
    fun_prop
  have hF_norm (p : ℕ × ℕ) (t : ℝ) : ‖F p t‖ = ‖b p.1 * b p.2‖ := by
    simp only [F, norm_mul, hmode_norm, mul_one]
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  -- The norms of the mode coefficients form a summable majorant on the interval.
  have hswap :
      (∫ t : ℝ in 0..(2 * Real.pi), ∑' p, F p t) =
        ∑' p, ∫ t : ℝ in 0..(2 * Real.pi), F p t := by
    simp_rw [intervalIntegral.integral_of_le hπ]
    symm
    refine integral_tsum_of_summable_integral_norm (fun p ↦ ?_) ?_
    · exact (hF_cont p).intervalIntegrable (μ := volume) 0 (2 * Real.pi) |>.1
    · simp_rw [← intervalIntegral.integral_of_le hπ, hF_norm,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact (hb_sum.mul_norm hb_sum).mul_left _
  let L : ℂ := ↑(2 * Real.pi : ℝ)
  have hF_integral (p : ℕ × ℕ) :
      (∫ t : ℝ in 0..(2 * Real.pi), F p t) =
        if freq p = 0 then L * (b p.1 * b p.2) else 0 := by
    have hshift (t : ℝ) :
        mode (freq p) (t - t₀.re) = mode (freq p) (-t₀.re) * mode (freq p) t := by
      rw [show t - t₀.re = -t₀.re + t by ring, hmode_add]
    simp_rw [F, hshift, ← mul_assoc, intervalIntegral.integral_const_mul, hmode_integral]
    split_ifs with hp
    · simp [hp, mode, L, mul_comm, mul_left_comm, mul_assoc]
    · simp
  let G (p : ℕ × ℕ) : ℂ := if freq p = 0 then L * (b p.1 * b p.2) else 0
  -- The only terms with nonzero integrals have indices whose difference is k.
  have hdiag : ∑' p, G p = ∑' n : ℕ, L * (b n * b (d + n)) := by
    by_cases hk : 0 ≤ k
    · have hd : (d : ℤ) = k := Int.natAbs_of_nonneg hk
      let e (n : ℕ) : ℕ × ℕ := (n, d + n)
      have he : Function.Injective e := fun _ _ h ↦ congrArg Prod.fst h
      have hsupport : Function.support G ⊆ Set.range e := by
        intro p hp
        have hf : freq p = 0 := by
          by_contra hn
          exact hp (if_neg hn)
        have heq : p.2 = d + p.1 := by
          dsimp [freq] at hf
          omega
        exact ⟨p.1, Prod.ext rfl heq.symm⟩
      rw [← he.tsum_eq (f := G) hsupport]
      apply tsum_congr
      intro n
      have hf : freq (e n) = 0 := by
        change k + (n : ℤ) - ((d + n : ℕ) : ℤ) = 0
        omega
      simp [G, hf, e]
    · have hd : (d : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
      let e (n : ℕ) : ℕ × ℕ := (d + n, n)
      have he : Function.Injective e := fun _ _ h ↦ congrArg Prod.snd h
      have hsupport : Function.support G ⊆ Set.range e := by
        intro p hp
        have hf : freq p = 0 := by
          by_contra hn
          exact hp (if_neg hn)
        have heq : p.1 = d + p.2 := by
          dsimp [freq] at hf
          omega
        exact ⟨p.2, Prod.ext heq.symm rfl⟩
      rw [← he.tsum_eq (f := G) hsupport]
      apply tsum_congr
      intro n
      have hf : freq (e n) = 0 := by
        change k + ((d + n : ℕ) : ℤ) - (n : ℤ) = 0
        omega
      simp [G, hf, e, mul_comm]
  let scale := mode k t₀.re / (R : ℂ) ^ m
  have hpoint (t : ℝ) :
      mode k t / (↑‖u t - Complex.exp (t₀ * I)‖ : ℂ) ^ m =
        scale * (∑' p, F p t) := by
    rw [← hseries, hnorm, Complex.ofReal_mul, mul_pow]
    have hshift : mode k t = mode k t₀.re * mode k (t - t₀.re) := by
      rw [← hmode_add, show t₀.re + (t - t₀.re) = t by ring]
    rw [hshift]
    simp [scale, z, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
  have hcoeff (n : ℕ) : c n = (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) := by
    unfold c
    rw [← Ring.multichoose_eq, eq_div_iff (by exact_mod_cast n.factorial_ne_zero)]
    rw [mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  have hhyper :
      (∑' n : ℕ, b n * b (d + n)) =
        (q : ℂ) ^ d * c d * ₂F₁ a (a + d) (d + 1 : ℂ) ((q : ℂ) ^ 2) := by
    rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hp :
        (ascPochhammer ℂ (d + n)).eval a =
          (ascPochhammer ℂ d).eval a * (ascPochhammer ℂ n).eval (a + d) := by
      rw [← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp]
      simp
    have hfact := factorial_mul_ascPochhammer ℂ d n
    have hd : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hdn : ((d + n).factorial : ℂ) ≠ 0 := by exact_mod_cast (d + n).factorial_ne_zero
    have hpoch : (ascPochhammer ℂ n).eval ((d : ℂ) + 1) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hfact
      exact hdn hfact.symm
    simp only [b, hcoeff, hp, smul_eq_mul, ← hfact, pow_add, pow_mul]
    field_simp
    <;> ring
  change (∫ t : ℝ in 0..(2 * Real.pi), mode k t / (↑‖u t - Complex.exp (t₀ * I)‖ : ℂ) ^ m) =
    L * mode k t₀.re / (R : ℂ) ^ m * (q : ℂ) ^ d *
      ((ascPochhammer ℂ d).eval a / (d.factorial : ℂ)) *
      ₂F₁ a (a + d) (d + 1 : ℂ) ((q : ℂ) ^ 2)
  simp_rw [hpoint, intervalIntegral.integral_const_mul, hswap, hF_integral]
  change scale * (∑' p, G p) = _
  rw [hdiag, tsum_mul_left, hhyper, hcoeff]
  unfold scale
  ring
