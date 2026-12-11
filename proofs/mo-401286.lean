import OMAStatements.S_mo_401286

namespace OMA.Mo401286Helper

open OMA.S_mo_401286

private lemma phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_sub (s t : ℝ) : phase (s - t) = phase s / phase t := by
  simp only [phase, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

private lemma phase_pow (n : ℕ) (t : ℝ) : phase t ^ n = phase ((n : ℝ) * t) := by
  simp only [phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma phase_ne_zero (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

private lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  simpa [phase] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  refine Complex.exp_eq_one_iff.mpr ⟨k, ?_⟩
  push_cast
  ring

private lemma phase_zero : phase 0 = 1 := by simpa using phase_int 0

private lemma phase_add_int (t : ℝ) (k : ℤ) : phase (t + k) = phase t := by
  rw [phase_add, phase_int, mul_one]

private noncomputable def rate (m : ℝ) : ℂ := (↑(2 * Real.pi * m) : ℂ) * Complex.I

private lemma hasDerivAt_phase_mul (m t : ℝ) :
    HasDerivAt (fun s : ℝ => phase (m * s)) (rate m * phase (m * t)) t := by
  have hr : HasDerivAt (fun s : ℝ => (2 * Real.pi * m) * s) (2 * Real.pi * m) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * m)
  have hc : HasDerivAt (fun s : ℝ => ((↑(2 * Real.pi * (m * s)) : ℂ) * Complex.I))
      (rate m) t := by
    simpa [rate, mul_assoc] using hr.ofReal_comp.mul_const Complex.I
  simpa [phase, mul_comm (Complex.exp _)] using hc.cexp

private lemma continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private lemma winding_mul_phase {c : ℂ} (hc : c ≠ 0) (m : ℝ) :
    winding (fun t => c * phase (m * t)) = m := by
  have hderiv (t : ℝ) :
      deriv (fun s => c * phase (m * s)) t / (c * phase (m * t)) = rate m := by
    rw [((hasDerivAt_phase_mul m t).const_mul c).deriv]
    field_simp [hc, phase_ne_zero]
  simp only [winding, hderiv]
  simp [rate, intervalIntegral.integral_const, mul_div_cancel_left₀, Real.pi_ne_zero]

private lemma winding_neg (g : ℝ → ℂ) : winding (fun t => -g t) = winding g := by
  have hderiv (t : ℝ) : deriv (fun s => -g s) t / (-g t) = deriv g t / g t := by
    change deriv (-g) t / (-g t) = _
    rw [deriv.neg, neg_div_neg_eq]
  simp only [winding, hderiv]

private lemma winding_dominant {c d : ℂ} (hcd : ‖d‖ < ‖c‖) (m n : ℤ) :
    winding (fun t => c * phase ((m : ℝ) * t) - d * phase ((n : ℝ) * t)) = (m : ℝ) := by
  have hc : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcd
    exact (norm_nonneg d).not_gt hcd
  let q := d / c
  let k := n - m
  let p : ℝ → ℂ := fun t => phase ((k : ℝ) * t)
  let u : ℝ → ℂ := fun t => 1 - q * p t
  let du : ℝ → ℂ := fun t => -(q * (rate (k : ℝ) * p t))
  have hp : Continuous p := continuous_phase.comp (continuous_const.mul continuous_id)
  have hu : Continuous u := continuous_const.sub (continuous_const.mul hp)
  have hdu : Continuous du := (continuous_const.mul (continuous_const.mul hp)).neg
  have hq : ‖q‖ < 1 := by
    rw [show q = d / c from rfl, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hc)).mpr hcd
  have hus (t : ℝ) : u t ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hle := Complex.re_le_norm (q * p t)
    have hnorm : ‖q * p t‖ = ‖q‖ := by simp [p, norm_phase]
    rw [hnorm] at hle
    simp only [u, Complex.sub_re, Complex.one_re]
    linarith
  have hun (t : ℝ) : u t ≠ 0 := Complex.slitPlane_ne_zero (hus t)
  have hud (t : ℝ) : HasDerivAt u (du t) t := by
    simpa [u, du, p, Pi.sub_def] using
      (hasDerivAt_const t (1 : ℂ)).sub ((hasDerivAt_phase_mul (k : ℝ) t).const_mul q)
  have hlog (t : ℝ) : HasDerivAt (fun s => Complex.log (u s)) (du t / u t) t := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Complex.hasDerivAt_log (hus t)).scomp t (hud t)
  have hfactor :
      (fun t => c * phase ((m : ℝ) * t) - d * phase ((n : ℝ) * t)) =
      (fun t => c * phase ((m : ℝ) * t) * u t) := by
    funext t
    have hph : phase ((m : ℝ) * t) * p t = phase ((n : ℝ) * t) := by
      dsimp [p]
      rw [← phase_add]
      congr 1
      dsimp [k]
      push_cast
      ring
    simp only [u, mul_sub, mul_one]
    rw [show c * phase ((m : ℝ) * t) * (q * p t) =
        (c * q) * (phase ((m : ℝ) * t) * p t) by ring, hph]
    simp [q, mul_div_cancel₀ _ hc]
  have hquot (t : ℝ) :
      deriv (fun s => c * phase ((m : ℝ) * s) * u s) t /
        (c * phase ((m : ℝ) * t) * u t) = rate (m : ℝ) + du t / u t := by
    change deriv ((fun s => c * phase ((m : ℝ) * s)) * u) t / _ = _
    rw [(((hasDerivAt_phase_mul (m : ℝ) t).const_mul c).mul (hud t)).deriv]
    field_simp [hc, phase_ne_zero, hun]
  have hprimitive (t : ℝ) :
      HasDerivAt (fun s : ℝ => rate (m : ℝ) * (s : ℂ) + Complex.log (u s))
        (rate (m : ℝ) + du t / u t) t := by
    simpa [Pi.add_def] using (((hasDerivAt_id t).ofReal_comp.const_mul (rate (m : ℝ))).add (hlog t))
  have hint : IntervalIntegrable (fun t => rate (m : ℝ) + du t / u t)
      MeasureTheory.volume 0 1 :=
    (continuous_const.add (hdu.div hu hun)).intervalIntegrable 0 1
  have hu10 : u 1 = u 0 := by simp [u, p, phase_int, phase_zero]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprimitive t) hint
  have him := Complex.imCLM.intervalIntegral_comp_comm hint
  change (∫ t in (0 : ℝ)..1, (rate (m : ℝ) + du t / u t).im) =
    (∫ t in (0 : ℝ)..1, (rate (m : ℝ) + du t / u t)).im at him
  have hend : rate (m : ℝ) * (↑(1 : ℝ) : ℂ) + Complex.log (u 1) -
      (rate (m : ℝ) * (↑(0 : ℝ) : ℂ) + Complex.log (u 0)) = rate (m : ℝ) := by
    rw [hu10]
    simp
  rw [hftc, hend] at him
  rw [hfactor]
  unfold winding
  simp only [hquot, him]
  simp [rate, mul_div_cancel_left₀, Real.pi_ne_zero]

private noncomputable def radius (x : ℝ) : ℝ := Real.sqrt (x / Real.pi)

private noncomputable def coeff (x y θ : ℝ) (n : ℕ) : ℂ :=
  (((radius x : ℂ) / (radius y : ℂ)) * phase θ) ^ n

private lemma radius_pos {x : ℝ} (hx : 0 < x) : 0 < radius x :=
  Real.sqrt_pos.2 (div_pos hx Real.pi_pos)

private lemma radius_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : radius x < radius y :=
  Real.sqrt_lt_sqrt (div_nonneg hx.le Real.pi_pos.le)
    ((div_lt_div_iff_of_pos_right Real.pi_pos).2 hxy)

private lemma norm_coeff (x y θ : ℝ) (n : ℕ) :
    ‖coeff x y θ n‖ = (radius x / radius y) ^ n := by
  have hr (z : ℝ) : 0 ≤ radius z := Real.sqrt_nonneg _
  simp [coeff, norm_phase, abs_of_nonneg (hr _)]

private lemma normalized_pow (x y θ β m t : ℝ) (n : ℕ) :
    (((radius x : ℂ) * phase (θ + m * t)) / ((radius y : ℂ) * phase β)) ^ n =
      coeff x y (θ - β) n * phase (((n : ℝ) * m) * t) := by
  rw [mul_div_mul_comm, ← phase_sub, show θ + m * t - β = θ - β + m * t by ring,
    phase_add, ← mul_assoc, mul_pow, phase_pow, mul_assoc]
  rfl

private lemma cast_toNat {k : ℤ} (hk : 0 ≤ k) : (k.toNat : ℝ) = (k : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hk

private lemma meridian_orbit (f : ℝ → ℝ) (x y : ℝ) (v w : ℤ × ℤ) (α β : ℝ × ℝ)
    (hw : IsReebLabel f y w) :
    meridianMap f y w β ∘ orbit f x v α =
      fun t => coeff x y (α.1 - β.1) w.1.toNat * phase ((↑(-v.2 * w.1) : ℝ) * t) -
        coeff (f x) (f y) (α.2 - β.2) (-w.2).toNat * phase ((↑(-v.1 * w.2) : ℝ) * t) := by
  funext t
  change (((radius x : ℂ) * phase (α.1 - (v.2 : ℝ) * t)) /
      ((radius y : ℂ) * phase β.1)) ^ w.1.toNat -
    (((radius (f x) : ℂ) * phase (α.2 + (v.1 : ℝ) * t)) /
      ((radius (f y) : ℂ) * phase β.2)) ^ (-w.2).toNat = _
  rw [show α.1 - (v.2 : ℝ) * t = α.1 + (-(v.2 : ℝ)) * t by ring,
    normalized_pow, normalized_pow,
    cast_toNat hw.1.le, cast_toNat (neg_nonneg.mpr hw.2.1.le)]
  push_cast
  ring

private lemma profile_lt {f : ℝ → ℝ} {a x y : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc 0 a) f) (ha0 : f a = 0)
    (hx : x ∈ Set.Ioo 0 a) (hy : y ∈ Set.Ioo 0 a) (hxy : x < y) (hypos : 0 < f y) :
    f y < f x := by
  have hfa : f a < f y := by simpa [ha0] using hypos
  have hanti := hconv.strictAntiOn (x := y) (y := a)
    (show a ∈ Set.Icc 0 a from ⟨(hy.1.trans hy.2).le, le_rfl⟩) hy.2 hfa
  exact hanti ⟨⟨hx.1.le, hx.2.le⟩, hxy.le⟩ ⟨⟨hy.1.le, hy.2.le⟩, Set.mem_Iic.mpr le_rfl⟩ hxy

private lemma frequency_le {f : ℝ → ℝ} {a x y : ℝ} {v w : ℤ × ℤ}
    (hconv : ConvexOn ℝ (Set.Icc 0 a) f)
    (hx : x ∈ Set.Ioo 0 a) (hy : y ∈ Set.Ioo 0 a) (hxy : x ≤ y)
    (hv : IsReebLabel f x v) (hw : IsReebLabel f y w) :
    -v.1 * w.2 ≤ -v.2 * w.1 := by
  have hvd := hv.2.2.2
  have hwd := hw.2.2.2
  have hs : (v.2 : ℝ) / (v.1 : ℝ) ≤ (w.2 : ℝ) / (w.1 : ℝ) := by
    rcases hxy.lt_or_eq with h | rfl
    · have hxs : x ∈ Set.Icc 0 a := ⟨hx.1.le, hx.2.le⟩
      have hys : y ∈ Set.Icc 0 a := ⟨hy.1.le, hy.2.le⟩
      exact (hconv.le_slope_of_hasDerivAt hxs hys h hvd).trans
        (hconv.slope_le_of_hasDerivAt hxs hys h hwd)
    · exact (hvd.deriv.symm.trans hwd.deriv).le
  have hpv : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast hv.1
  have hpw : (0 : ℝ) < (w.1 : ℝ) := by exact_mod_cast hw.1
  have hm := (div_le_div_iff₀ hpv hpw).mp hs
  have hm' : -(v.1 : ℝ) * (w.2 : ℝ) ≤ -(v.2 : ℝ) * (w.1 : ℝ) := by linarith
  exact_mod_cast hm'

private lemma norm_coeff_lt {x y u v s t : ℝ} {m n : ℕ}
    (hx : 0 < x) (hxy : x < y) (hv : 0 < v) (hvu : v < u) (hm : m ≠ 0) (hn : n ≠ 0) :
    ‖coeff x y s m‖ < ‖coeff u v t n‖ := by
  rw [norm_coeff, norm_coeff]
  have h₁ : radius x / radius y < 1 :=
    (div_lt_one (radius_pos (hx.trans hxy))).mpr (radius_lt hx hxy)
  have h₂ : 1 < radius u / radius v :=
    (one_lt_div (radius_pos hv)).mpr (radius_lt hv hvu)
  exact (pow_lt_one₀ (div_nonneg (radius_pos hx).le (radius_pos (hx.trans hxy)).le) h₁ hm).trans
    (one_lt_pow₀ h₂ hn)

private lemma phase_difference_integer {s t : ℝ} (h : phase s = phase t) :
    ∃ k : ℤ, s - t = (k : ℝ) := by
  have he : phase (s - t) = 1 := by rw [phase_sub, h, div_self (phase_ne_zero t)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  have hh : 2 * Real.pi * (s - t) = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hk
  rw [mul_comm (k : ℝ)] at hh
  exact ⟨k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hh⟩

private lemma coeff_same {x : ℝ} (hx : 0 < x) (θ : ℝ) (n : ℕ) :
    coeff x x θ n = phase ((n : ℝ) * θ) := by
  have hr : (radius x : ℂ) ≠ 0 := by exact_mod_cast (radius_pos hx).ne'
  simp [coeff, hr, phase_pow]

private lemma equal_fiber_coeff_ne {f : ℝ → ℝ} {x : ℝ} {v w : ℤ × ℤ} {α β : ℝ × ℝ}
    (hx : 0 < x) (hf : 0 < f x) (hw : IsReebLabel f x w)
    (hd : Disjoint (Set.range (orbit f x v α)) (Set.range (orbit f x w β))) :
    coeff x x (α.1 - β.1) w.1.toNat ≠ coeff (f x) (f x) (α.2 - β.2) (-w.2).toNat := by
  intro hc
  rw [coeff_same hx, coeff_same hf, cast_toNat hw.1.le,
    cast_toNat (neg_nonneg.mpr hw.2.1.le)] at hc
  obtain ⟨k, hk⟩ := phase_difference_integer hc
  let A := Int.gcdA w.1 w.2
  let B := Int.gcdB w.1 w.2
  have hab : w.1 * A + w.2 * B = 1 := by
    rw [← Int.gcd_eq_gcd_ab, Int.gcd_def, hw.2.2.1.gcd_eq_one]
    rfl
  have habr : (w.1 : ℝ) * (A : ℝ) + (w.2 : ℝ) * (B : ℝ) = 1 := by exact_mod_cast hab
  have hw₂ : (w.2 : ℝ) ≠ 0 := by exact_mod_cast hw.2.1.ne
  let t : ℝ := (α.1 - β.1 - (↑(k * A) : ℝ)) / -(w.2 : ℝ)
  have ht : -(w.2 : ℝ) * t = α.1 - β.1 - (↑(k * A) : ℝ) := by
    dsimp [t]
    field_simp [hw₂]
  have h₁ : β.1 - (w.2 : ℝ) * t = α.1 + (↑(-(k * A)) : ℝ) := by
    push_cast at ht ⊢
    linarith only [ht]
  have h₂ : β.2 + (w.1 : ℝ) * t = α.2 + (↑(-(k * B)) : ℝ) := by
    apply mul_right_cancel₀ hw₂
    push_cast at hk ht ⊢
    linear_combination -(w.1 : ℝ) * ht - hk + (k : ℝ) * habr
  have hmeet : orbit f x w β t = orbit f x v α 0 := by
    simp only [orbit, h₁, h₂, phase_add_int, mul_zero, sub_zero, add_zero]
  exact Set.disjoint_left.mp hd ⟨0, rfl⟩ ⟨t, hmeet⟩

end OMA.Mo401286Helper

open OMA.Mo401286Helper OMA.S_mo_401286

theorem OMA.solution : type_of% @OMA.S_mo_401286.main := by
  intro a b f ha hb hcontinuous hconv h0 ha0 hrange hpositive hsmooth
    x y hx hy v w hv hw α β hdisjoint
  have hfx : 0 < f x := hpositive x ⟨hx.1.le, hx.2⟩
  have hfy : 0 < f y := hpositive y ⟨hy.1.le, hy.2⟩
  have hp : w.1.toNat ≠ 0 := by
    have := hw.1
    omega
  have hq : (-w.2).toNat ≠ 0 := by
    have := hw.2.1
    omega
  let c := coeff x y (α.1 - β.1) w.1.toNat
  let d := coeff (f x) (f y) (α.2 - β.2) (-w.2).toNat
  let m := -v.2 * w.1
  let n := -v.1 * w.2
  have hn_le (h : x ≤ y) : n ≤ m := frequency_le hconv hx hy h hv hw
  have hm_le (h : y ≤ x) : m ≤ n := by
    simpa [m, n, neg_mul, mul_comm] using frequency_le hconv hy hx h hw hv
  unfold linking
  rw [meridian_orbit f x y v w α β hw]
  change winding (fun t => c * phase ((m : ℝ) * t) - d * phase ((n : ℝ) * t)) =
    (↑(min n m) : ℝ)
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have hcd : ‖c‖ < ‖d‖ :=
      norm_coeff_lt hx.1 hxy hfy (profile_lt hconv ha0 hx hy hxy hfy) hp hq
    have hflip : (fun t : ℝ => c * phase ((m : ℝ) * t) - d * phase ((n : ℝ) * t)) =
        (fun t : ℝ => -(d * phase ((n : ℝ) * t) - c * phase ((m : ℝ) * t))) := by
      funext t
      ring
    rw [hflip, winding_neg, winding_dominant hcd, min_eq_left (hn_le hxy.le)]
  · subst y
    have hmn : m = n := le_antisymm (hm_le le_rfl) (hn_le le_rfl)
    have hcd : c ≠ d := equal_fiber_coeff_ne hx.1 hfx hw hdisjoint
    rw [hmn, min_self]
    simp only [← sub_mul]
    exact winding_mul_phase (sub_ne_zero.mpr hcd) (n : ℝ)
  · have hdc : ‖d‖ < ‖c‖ :=
      norm_coeff_lt hfx (profile_lt hconv ha0 hy hx hyx hfx) hy.1 hyx hq hp
    rw [winding_dominant hdc, min_eq_right (hm_le hyx.le)]
