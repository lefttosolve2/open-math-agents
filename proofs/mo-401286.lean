import OMAStatements.S_mo_401286

-- Crux: For all (A B : ℂ) (m n : ℤ), if ‖B‖ < ‖A‖, then
-- winding (fun t : ℝ => A * phase ((m : ℝ) * t) - B * phase ((n : ℝ) * t)) = (m : ℝ).
-- After factoring out the dominant term, the periodic quotient stays in
-- the right half-plane, where its principal logarithm has zero net change.

open OMA.S_mo_401286

private noncomputable def freq (m : ℤ) (t : ℝ) : ℂ :=
  phase ((m : ℝ) * t)

private noncomputable def rate (m : ℤ) : ℂ :=
  ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem freq_add (m n : ℤ) (t : ℝ) :
    freq (m + n) t = freq m t * freq n t := by
  simp only [freq, Int.cast_add, add_mul, phase_add]

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem freq_norm (m : ℤ) (t : ℝ) : ‖freq m t‖ = 1 :=
  phase_norm _

private theorem freq_ne (m : ℤ) (t : ℝ) : freq m t ≠ 0 := by
  unfold freq phase
  exact Complex.exp_ne_zero _

private theorem freq_zero (m : ℤ) : freq m 0 = 1 := by
  simp [freq, phase]

private theorem freq_one (m : ℤ) : freq m 1 = 1 := by
  unfold freq phase
  push_cast
  rw [mul_one]
  have h : (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [h]
  exact Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩

private theorem freq_hasDerivAt (m : ℤ) (t : ℝ) :
    HasDerivAt (freq m) (rate m * freq m t) t := by
  have h := (((hasDerivAt_id t).const_mul (2 * Real.pi * (m : ℝ))).ofReal_comp.mul_const
    Complex.I).cexp
  rw [mul_comm (rate m) (freq m t)]
  change HasDerivAt (fun x : ℝ => Complex.exp (↑(2 * Real.pi * ((m : ℝ) * x)) * Complex.I)) _ t
  simpa only [freq, phase, rate, id_eq, mul_one, mul_assoc] using h

private theorem winding_dominant (A B : ℂ) (m n : ℤ) (h : ‖B‖ < ‖A‖) :
    winding (fun t => A * freq m t - B * freq n t) = (m : ℝ) := by
  have hA : A ≠ 0 := by
    intro he
    rw [he, norm_zero] at h
    exact (not_lt_of_ge (norm_nonneg _)) h
  let p (t : ℝ) := A * freq m t
  let q (t : ℝ) := 1 - (B / A) * freq (n - m) t
  let q' (t : ℝ) := -((B / A) * (rate (n - m) * freq (n - m) t))
  have hq (t : ℝ) : HasDerivAt q (q' t) t := by
    exact ((freq_hasDerivAt (n - m) t).const_mul (B / A)).const_sub 1
  have hp (t : ℝ) : HasDerivAt p (rate m * p t) t := by
    simpa only [p, mul_left_comm A] using (freq_hasDerivAt m t).const_mul A
  have hpn (t : ℝ) : p t ≠ 0 := mul_ne_zero hA (freq_ne _ _)
  have hqr (t : ℝ) : 0 < (q t).re := by
    have hn : ‖(B / A) * freq (n - m) t‖ < 1 := by
      rw [norm_mul, freq_norm, mul_one, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hA)).mpr h
    have hr := (Complex.re_le_norm ((B / A) * freq (n - m) t)).trans_lt hn
    simp only [q, Complex.sub_re, Complex.one_re]
    linarith
  have hqn (t : ℝ) : q t ≠ 0 := by
    intro he
    have hr := hqr t
    rw [he, Complex.zero_re] at hr
    exact (lt_irrefl 0) hr
  have hqs (t : ℝ) : q t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (hqr t))
  have hfactor : (fun t => A * freq m t - B * freq n t) = fun t => p t * q t := by
    funext t
    have he : freq m t * freq (n - m) t = freq n t := by
      rw [← freq_add, show m + (n - m) = n by omega]
    change A * freq m t - B * freq n t =
      A * freq m t * (1 - B / A * freq (n - m) t)
    rw [← he]
    field_simp
  have hlogder (t : ℝ) :
      HasDerivAt (fun s => (Complex.log (q s)).im) ((q' t / q t).im) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hq t).clog_real (hqs t))
  have hrate : (rate m).im = 2 * Real.pi * (m : ℝ) := by simp [rate, Complex.mul_im]
  have hder (t : ℝ) :
      HasDerivAt (fun s => (rate m).im * s + (Complex.log (q s)).im)
        ((deriv (fun s => p s * q s) t / (p t * q t)).im) t := by
    have hh := ((hasDerivAt_id t).const_mul (rate m).im).fun_add (hlogder t)
    rw [show deriv (fun s => p s * q s) t =
      rate m * p t * q t + p t * q' t from ((hp t).fun_mul (hq t)).deriv]
    rw [show (rate m * p t * q t + p t * q' t) / (p t * q t) =
      rate m + q' t / q t by field_simp [hpn t, hqn t], Complex.add_im]
    simpa only [id_eq, mul_one] using hh
  have hcont : Continuous (fun t => (deriv (fun s => p s * q s) t / (p t * q t)).im) := by
    have hpcont : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
    have hqcont : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
    have hfcont : Continuous (freq (n - m)) :=
      continuous_iff_continuousAt.mpr fun t => (freq_hasDerivAt (n - m) t).continuousAt
    have hqc : Continuous q' := (continuous_const.mul (continuous_const.mul hfcont)).neg
    have hf : (fun t => (deriv (fun s => p s * q s) t / (p t * q t)).im) =
        fun t => ((rate m * p t * q t + p t * q' t) / (p t * q t)).im := by
      funext t
      rw [((hp t).fun_mul (hq t)).deriv]
    rw [hf]
    exact Complex.continuous_im.comp
      ((((continuous_const.mul hpcont).mul hqcont).add (hpcont.mul hqc)).div
        (hpcont.mul hqcont) (fun t => mul_ne_zero (hpn t) (hqn t)))
  have hqper : q 1 = q 0 := by simp [q, freq_one, freq_zero]
  rw [hfactor, winding]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hcont.intervalIntegrable 0 1)]
  simp only [hqper, mul_one, mul_zero, zero_add, add_sub_cancel_right, hrate]
  field_simp [Real.pi_ne_zero]

private theorem phase_ne (u : ℝ) : phase u ≠ 0 := Complex.exp_ne_zero _

private theorem phase_nat_mul (k : ℕ) (u : ℝ) : phase ((k : ℝ) * u) = phase u ^ k := by
  induction k with
  | zero => simp [phase]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

private theorem phase_add_int (u : ℝ) (k : ℤ) : phase (u + (k : ℝ)) = phase u := by
  have h : phase (k : ℝ) = 1 := by
    simpa only [freq, mul_one] using freq_one k
  rw [phase_add, h, mul_one]

private theorem int_of_phase_eq {u v : ℝ} (h : phase u = phase v) :
    ∃ k : ℤ, u - v = (k : ℝ) := by
  have hs : phase (u - v) = 1 := by
    apply mul_right_cancel₀ (phase_ne v)
    rw [← phase_add, sub_add_cancel, h, one_mul]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hs
  refine ⟨k, ?_⟩
  have hi := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
    mul_one, mul_zero, zero_mul, add_zero, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat] at hi
  apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
  nlinarith only [hi]

-- A Bézout identity gives a common orbit time from the relation between the phases.
private theorem phase_pair (p q : ℤ) (hcop : p.gcd q = 1) {u v : ℝ}
    (h : phase ((p : ℝ) * u) = phase ((q : ℝ) * v)) :
    ∃ t : ℝ, phase u = phase ((q : ℝ) * t) ∧ phase v = phase ((p : ℝ) * t) := by
  obtain ⟨k, hk⟩ := int_of_phase_eq h
  let i := p.gcdA q
  let j := p.gcdB q
  have hijInt : p * i + q * j = 1 := by
    have hb := Int.gcd_eq_gcd_ab p q
    rw [hcop] at hb
    exact hb.symm
  have hij : (p : ℝ) * (i : ℝ) + (q : ℝ) * (j : ℝ) = 1 := by exact_mod_cast hijInt
  let t := (i : ℝ) * v + (j : ℝ) * u
  have htq : (q : ℝ) * t = u + ((-(i * k) : ℤ) : ℝ) := by
    dsimp [t]
    push_cast
    linear_combination u * hij - (i : ℝ) * hk
  have htp : (p : ℝ) * t = v + ((j * k : ℤ) : ℝ) := by
    dsimp [t]
    push_cast
    linear_combination v * hij + (j : ℝ) * hk
  exact ⟨t, by rw [htq, phase_add_int], by rw [htp, phase_add_int]⟩

private noncomputable def coefficient (r s u : ℝ) (k : ℕ) : ℂ :=
  ((↑(Real.sqrt (r / Real.pi) / Real.sqrt (s / Real.pi)) : ℂ) * phase u) ^ k

private theorem coefficient_norm (r s u : ℝ) (k : ℕ) :
    ‖coefficient r s u k‖ = (Real.sqrt (r / Real.pi) / Real.sqrt (s / Real.pi)) ^ k := by
  rw [coefficient, norm_pow, norm_mul, phase_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg]
  positivity

private theorem coefficient_lt_one {r s u : ℝ} {k : ℕ} (hr : 0 < r) (hrs : r < s)
    (hk : 0 < k) : ‖coefficient r s u k‖ < 1 := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sqrt (s / Real.pi) := Real.sqrt_pos.2 (div_pos (hr.trans hrs) hpi)
  have hlt : Real.sqrt (r / Real.pi) < Real.sqrt (s / Real.pi) :=
    Real.sqrt_lt_sqrt (div_nonneg hr.le hpi.le) ((div_lt_div_iff_of_pos_right hpi).2 hrs)
  rw [coefficient_norm]
  simpa only [one_pow] using
    pow_lt_pow_left₀ ((div_lt_one hs).2 hlt)
      (div_nonneg (Real.sqrt_nonneg _) hs.le) hk.ne'

private theorem one_lt_coefficient {r s u : ℝ} {k : ℕ} (hs : 0 < s) (hsr : s < r)
    (hk : 0 < k) : 1 < ‖coefficient r s u k‖ := by
  have hpi := Real.pi_pos
  have hs' : 0 < Real.sqrt (s / Real.pi) := Real.sqrt_pos.2 (div_pos hs hpi)
  have hlt : Real.sqrt (s / Real.pi) < Real.sqrt (r / Real.pi) :=
    Real.sqrt_lt_sqrt (div_nonneg hs.le hpi.le) ((div_lt_div_iff_of_pos_right hpi).2 hsr)
  rw [coefficient_norm]
  exact one_lt_pow₀ ((one_lt_div hs').2 hlt) hk.ne'

private theorem coefficient_self {r : ℝ} (hr : 0 < r) (u : ℝ) (k : ℕ) :
    coefficient r r u k = phase ((k : ℝ) * u) := by
  have hs : Real.sqrt (r / Real.pi) ≠ 0 := by positivity
  simp [coefficient, hs, phase_nat_mul]

private theorem meridian_term (r s u β : ℝ) (m : ℤ) (k : ℕ) (t : ℝ) :
    (((Real.sqrt (r / Real.pi) : ℂ) * phase (u + (m : ℝ) * t)) /
      ((Real.sqrt (s / Real.pi) : ℂ) * phase β)) ^ k =
    coefficient r s (u - β) k * freq ((k : ℤ) * m) t := by
  have hphase : phase (u + (m : ℝ) * t) =
      phase (u - β) * freq m t * phase β := by
    rw [freq, ← phase_add, ← phase_add]
    congr 1
    ring
  have hfreq : freq m t ^ k = freq ((k : ℤ) * m) t := by
    unfold freq
    rw [← phase_nat_mul]
    push_cast
    congr 1
    ring
  rw [hphase, ← mul_assoc, mul_div_mul_right _ _ (phase_ne β)]
  have he :
      ((Real.sqrt (r / Real.pi) : ℂ) * (phase (u - β) * freq m t)) /
        (Real.sqrt (s / Real.pi) : ℂ) =
      ((Real.sqrt (r / Real.pi) / Real.sqrt (s / Real.pi) : ℝ) : ℂ) *
        phase (u - β) * freq m t := by
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [he, mul_pow, hfreq]
  rfl

private theorem meridian_expansion (f : ℝ → ℝ) (x y : ℝ) (v w : ℤ × ℤ) (α β : ℝ × ℝ)
    (hw₁ : 0 < w.1) (hw₂ : w.2 < 0) :
    (meridianMap f y w β ∘ orbit f x v α) = fun t =>
      coefficient x y (α.1 - β.1) w.1.toNat * freq (-v.2 * w.1) t -
        coefficient (f x) (f y) (α.2 - β.2) (-w.2).toNat * freq (-w.2 * v.1) t := by
  have h₁ := Int.toNat_of_nonneg hw₁.le
  have h₂ := Int.toNat_of_nonneg (neg_nonneg.mpr hw₂.le)
  funext t
  simp only [Function.comp_apply, meridianMap, orbit]
  rw [show α.1 - (v.2 : ℝ) * t = α.1 + ((-v.2 : ℤ) : ℝ) * t by push_cast; ring]
  simp only [meridian_term, h₁, h₂]
  rw [mul_comm w.1 (-v.2)]

private theorem coefficients_ne_of_disjoint {f : ℝ → ℝ} {x : ℝ}
    {v w : ℤ × ℤ} {α β : ℝ × ℝ} (hx : 0 < x) (hfx : 0 < f x)
    (hw₁ : 0 < w.1) (hw₂ : w.2 < 0) (hwcop : Nat.Coprime w.1.natAbs w.2.natAbs)
    (hd : Disjoint (Set.range (orbit f x v α)) (Set.range (orbit f x w β))) :
    coefficient x x (α.1 - β.1) w.1.toNat ≠
      coefficient (f x) (f x) (α.2 - β.2) (-w.2).toNat := by
  intro he
  have h₁ : (w.1.toNat : ℝ) = (w.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw₁.le
  have h₂ : ((-w.2).toNat : ℝ) = ((-w.2 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hw₂.le)
  rw [coefficient_self hx, coefficient_self hfx, h₁, h₂] at he
  have hcop : w.1.gcd (-w.2) = 1 := by
    rw [Int.gcd_neg, Int.gcd_def]
    exact hwcop
  obtain ⟨t, hfirst, hsecond⟩ := phase_pair w.1 (-w.2) hcop he
  have ha₁ : phase α.1 = phase (β.1 - (w.2 : ℝ) * t) := by
    calc
      phase α.1 = phase β.1 * phase (α.1 - β.1) := by
        rw [← phase_add]
        congr 1
        ring
      _ = phase (β.1 - (w.2 : ℝ) * t) := by
        rw [hfirst, ← phase_add]
        push_cast
        congr 1
        ring
  have ha₂ : phase α.2 = phase (β.2 + (w.1 : ℝ) * t) := by
    rw [phase_add, ← hsecond, ← phase_add]
    congr 1
    ring
  have horbit : orbit f x v α 0 = orbit f x w β t := by
    simp only [orbit, mul_zero, sub_zero, add_zero, ha₁, ha₂]
  exact Set.disjoint_left.mp hd ⟨0, rfl⟩ ⟨t, horbit.symm⟩

private theorem profile_lt {a : ℝ} {f : ℝ → ℝ} (hconvex : ConvexOn ℝ (Set.Icc 0 a) f)
    (ha0 : f a = 0) {x y : ℝ} (hx : x ∈ Set.Ioo 0 a) (hy : y ∈ Set.Ioo 0 a)
    (hfy : 0 < f y) (hxy : x < y) : f y < f x := by
  have h := hconvex.slope_mono_adjacent (Set.Ioo_subset_Icc_self hx)
    (show a ∈ Set.Icc 0 a from ⟨hx.1.le.trans hx.2.le, le_rfl⟩) hxy hy.2
  rw [ha0] at h
  have hright : (0 - f y) / (a - y) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hfy) (sub_pos.mpr hy.2)
  have hnum := (div_lt_iff₀ (sub_pos.mpr hxy)).mp (h.trans_lt hright)
  simpa only [zero_mul, sub_neg] using hnum

private theorem frequencies_le {v w : ℤ × ℤ} (hv : 0 < v.1) (hw : 0 < w.1)
    (h : (v.2 : ℝ) / (v.1 : ℝ) ≤ (w.2 : ℝ) / (w.1 : ℝ)) :
    -w.2 * v.1 ≤ -v.2 * w.1 := by
  have hc := (div_le_div_iff₀ (show (0 : ℝ) < v.1 by exact_mod_cast hv)
    (show (0 : ℝ) < w.1 by exact_mod_cast hw)).mp h
  exact_mod_cast (show -(w.2 : ℝ) * (v.1 : ℝ) ≤ -(v.2 : ℝ) * (w.1 : ℝ) by
    nlinarith only [hc])

theorem OMA.solution : type_of% @OMA.S_mo_401286.main := by
  intro a b f ha hb hcontinuous hconvex h0 ha0 hrange hpositive hsmooth
    x y hx hy v w hv hw α β hd
  obtain ⟨hv₁, hv₂, hvcop, hvd⟩ := hv
  obtain ⟨hw₁, hw₂, hwcop, hwd⟩ := hw
  have hfx := hpositive x ⟨hx.1.le, hx.2⟩
  have hfy := hpositive y ⟨hy.1.le, hy.2⟩
  have hx' := Set.Ioo_subset_Icc_self hx
  have hy' := Set.Ioo_subset_Icc_self hy
  have hk₁ : 0 < w.1.toNat := by omega
  have hk₂ : 0 < (-w.2).toNat := by omega
  rw [linking, meridian_expansion f x y v w α β hw₁ hw₂,
    show -v.1 * w.2 = -w.2 * v.1 by ring]
  let A := coefficient x y (α.1 - β.1) w.1.toNat
  let B := coefficient (f x) (f y) (α.2 - β.2) (-w.2).toNat
  let m := -v.2 * w.1
  let n := -w.2 * v.1
  change winding (fun t => A * freq m t - B * freq n t) = ((min n m : ℤ) : ℝ)
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have hsl := (hconvex.le_slope_of_hasDerivAt hx' hy' hxy hvd).trans
      (hconvex.slope_le_of_hasDerivAt hx' hy' hxy hwd)
    have hnm : n ≤ m := frequencies_le hv₁ hw₁ hsl
    have hfxy := profile_lt hconvex ha0 hx hy hfy hxy
    have hab : ‖A‖ < ‖B‖ :=
      (coefficient_lt_one hx.1 hxy hk₁).trans (one_lt_coefficient hfy hfxy hk₂)
    have he : (fun t => A * freq m t - B * freq n t) =
        fun t => (-B) * freq n t - (-A) * freq m t := by
      funext t
      ring
    rw [min_eq_left hnm, he]
    exact winding_dominant _ _ _ _ (by simpa only [norm_neg] using hab)
  · subst y
    have hsl := hvd.unique hwd
    have hmn : m = n := le_antisymm (frequencies_le hw₁ hv₁ hsl.ge)
      (frequencies_le hv₁ hw₁ hsl.le)
    have hAB : A ≠ B := coefficients_ne_of_disjoint hx.1 hfx hw₁ hw₂ hwcop hd
    have he : (fun t => A * freq m t - B * freq n t) =
        fun t => (A - B) * freq m t - 0 * freq m t := by
      rw [← hmn]
      funext t
      ring
    rw [min_eq_right hmn.le, he]
    exact winding_dominant _ _ _ _ (by simpa only [norm_zero, norm_pos_iff, sub_ne_zero] using hAB)
  · have hsl := (hconvex.le_slope_of_hasDerivAt hy' hx' hyx hwd).trans
      (hconvex.slope_le_of_hasDerivAt hy' hx' hyx hvd)
    have hmn : m ≤ n := frequencies_le hw₁ hv₁ hsl
    have hfyx := profile_lt hconvex ha0 hy hx hfx hyx
    have hab : ‖B‖ < ‖A‖ :=
      (coefficient_lt_one hfx hfyx hk₂).trans (one_lt_coefficient hy.1 hyx hk₁)
    rw [min_eq_right hmn]
    exact winding_dominant _ _ _ _ hab
