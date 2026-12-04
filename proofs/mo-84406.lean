import OMAStatements.S_mo_84406

open Set MeasureTheory Real intervalIntegral Filter Topology
namespace Mo84406

noncomputable def B : ℝ := π / 2
noncomputable def W (x : ℝ) := Real.log (1 + cos x) - Real.log (sin x) + B
lemma Bpos : 0 < B := half_pos pi_pos
lemma trig {x : ℝ} (hx : x ∈ Ioc 0 B) : 0 < sin x ∧ 0 ≤ cos x := by
  have hb : B < π := by unfold B; linarith [pi_pos]
  exact ⟨sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt hb),
    cos_nonneg_of_mem_Icc ⟨by unfold B at *; linarith [pi_pos, hx.1], hx.2⟩⟩
lemma W_eq {x : ℝ} (hx : x ∈ Ioc 0 B) : W x = Real.log (sin x / (1 - cos x)) + B := by
  have ⟨hs,hc⟩ := trig hx
  have hc' : cos x < 1 := by
    nlinarith [sin_sq_add_cos_sq x, mul_pos hs hs, cos_le_one x]
  rw [W, ← Real.log_div (by positivity : (1 + cos x) ≠ 0) hs.ne']
  congr 2
  apply (div_eq_div_iff hs.ne' (sub_pos.mpr hc').ne').2
  nlinarith [sin_sq_add_cos_sq x]
lemma W_nonneg {x : ℝ} (hx : x ∈ Ioc 0 B) : 0 ≤ W x := by
  have ⟨hs,hc⟩ := trig hx
  rw [W, ← Real.log_div (by positivity : (1 + cos x) ≠ 0) hs.ne']
  exact add_nonneg (Real.log_nonneg ((le_div_iff₀ hs).2 (by linarith [sin_le_one x]))) Bpos.le
lemma W_B : W B = B := by simp [W, B]
lemma W_deriv {x : ℝ} (hx : x ∈ Ioc 0 B) : HasDerivAt W (-(1 / sin x)) x := by
  have ⟨hs,hc⟩ := trig hx
  have hp : 0 < 1 + cos x := by positivity
  have hh := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_cos x)).log hp.ne').sub
    ((hasDerivAt_sin x).log hs.ne') |>.add_const B
  change HasDerivAt W ((0 + -sin x) / (1 + cos x) - cos x / sin x) x at hh
  convert hh using 1
  field_simp
  nlinarith [sin_sq_add_cos_sq x]
lemma W_int : IntervalIntegrable W volume 0 B := by
  have hc : ContinuousOn (fun x : ℝ => Real.log (1 + cos x)) (Icc 0 B) := by
    apply (continuous_const.add continuous_cos).continuousOn.log
    intro x hx
    have hh : -(π / 2) ≤ x := by linarith [hx.1, pi_pos]
    have hcos : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨hh, hx.2⟩
    exact (by linarith : 0 < 1 + cos x).ne'
  exact ((hc.intervalIntegrable_of_Icc Bpos.le).sub intervalIntegrable_log_sin).add intervalIntegrable_const
lemma W_cont {a : ℝ} (ha : 0 < a) : ContinuousOn W (Icc a B) := by
  intro x hx
  exact (W_deriv ⟨ha.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt
lemma W_anti {a : ℝ} (ha : 0 < a) : AntitoneOn W (Icc a B) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a B) (W_cont ha)
  · rw [interior_Icc]
    exact fun x hx => (W_deriv ⟨ha.trans hx.1,hx.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have h : x ∈ Ioc 0 B := ⟨ha.trans hx.1,hx.2.le⟩
    rw [(W_deriv h).deriv]
    exact neg_nonpos.mpr (div_nonneg zero_le_one (trig h).1.le)

noncomputable def D (y : ℝ → ℝ) := derivWithin y (Icc 0 B)
noncomputable def R (u v : ℝ) := Real.sqrt (u^2 + v^2)
noncomputable def F (y : ℝ → ℝ) (x : ℝ) := W x * R (y x) (D y x) + B * D y x + 1
lemma D_cont {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 B)) : ContinuousOn (D y) (Icc 0 B) :=
  hy.continuousOn_derivWithin (uniqueDiffOn_Icc Bpos) le_rfl
lemma D_at {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 B)) {x : ℝ} (hx : x ∈ Ioo 0 B) : HasDerivAt y (D y x) x :=
  ((hy.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
lemma F_int {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 B)) : IntervalIntegrable (F y) volume 0 B := by
  have hr : ContinuousOn (fun x => R (y x) (D y x)) (Icc 0 B) :=
    ((hy.continuousOn.pow 2).add ((D_cont hy).pow 2)).sqrt
  exact ((W_int.mul_continuousOn (by simpa [uIcc_of_le Bpos.le] using hr)).add
    ((D_cont hy).intervalIntegrable_of_Icc Bpos.le |>.const_mul B)).add intervalIntegrable_const
lemma F_eq {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 B)) : OMA.S_mo_84406.functional y = ∫ x in 0..B, F y x := by
  unfold OMA.S_mo_84406.functional
  change (∫ x in 0..B, _) = _
  apply integral_congr_Ioo_of_le Bpos.le
  intro x hx
  simp only [if_neg (ne_of_gt hx.1), F, R, (D_at hy hx).deriv, W_eq ⟨hx.1,hx.2.le⟩, B]
  ring
lemma F_subint {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 B)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B) : IntervalIntegrable (F y) volume a b :=
  (F_int hy).mono_set (by rw [uIcc_of_le hab, uIcc_of_le Bpos.le]; exact Icc_subset_Icc ha hb)

lemma R_nonneg (u v : ℝ) : 0 ≤ R u v := sqrt_nonneg _
lemma R_sq (u v : ℝ) : R u v ^ 2 = u^2 + v^2 := sq_sqrt (by positivity)
lemma dot_le (a b c d : ℝ) : a*c + b*d ≤ R a b * R c d := by
  have hs : (a*c + b*d)^2 ≤ (R a b * R c d)^2 := by
    rw [mul_pow, R_sq, R_sq]
    nlinarith [sq_nonneg (a*d-b*c)]
  have hp := mul_nonneg (R_nonneg a b) (R_nonneg c d)
  nlinarith
lemma R_add (a b c d : ℝ) : R (a+c) (b+d) ≤ R a b + R c d := by
  have hs : R (a+c) (b+d)^2 ≤ (R a b + R c d)^2 := by
    rw [R_sq, add_sq (R a b), R_sq, R_sq]
    nlinarith [dot_le a b c d]
  have hp := add_nonneg (R_nonneg a b) (R_nonneg c d)
  nlinarith
lemma R_mul {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) : R (t*a) (t*b) = t * R a b := by
  unfold R
  rw [mul_pow,mul_pow, ← mul_add, sqrt_mul (sq_nonneg t), sqrt_sq ht]
lemma R_smooth (y v h w t e : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    R ((1-t)*y+t*h+e) ((1-t)*v+t*w) + R (t*y+(1-t)*h-e) (t*v+(1-t)*w)
      ≤ R y v + R h w + 2 * |e| := by
  have h1 := R_add ((1-t)*y+t*h) ((1-t)*v+t*w) e 0
  have h2 := R_add (t*y+(1-t)*h) (t*v+(1-t)*w) (-e) 0
  have h3 := R_add ((1-t)*y) ((1-t)*v) (t*h) (t*w)
  have h4 := R_add (t*y) (t*v) ((1-t)*h) ((1-t)*w)
  have hR (u : ℝ) : R u 0 = |u| := by simp [R, sqrt_sq_eq_abs]
  simp only [add_zero, hR, abs_neg, ← sub_eq_add_neg] at h1 h2
  rw [R_mul (sub_nonneg.mpr ht'), R_mul ht] at h3
  rw [R_mul ht, R_mul (sub_nonneg.mpr ht')] at h4
  linarith

noncomputable def P (t : ℝ) := ∫ x in 0..t, smoothTransition x
lemma P_deriv (t : ℝ) : HasDerivAt P (smoothTransition t) t := by
  exact integral_hasDerivAt_right (smoothTransition.continuous.intervalIntegrable 0 t)
    smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    smoothTransition.continuous.continuousAt
lemma P_cd : ContDiff ℝ 1 P := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (P_deriv x).differentiableAt, ?_⟩
  have hh : deriv P = smoothTransition := funext fun x => (P_deriv x).deriv
  rw [hh]
  exact smoothTransition.continuous
lemma P_zero {t : ℝ} (ht : t ≤ 0) : P t = 0 := by
  unfold P
  rw [← neg_inj, ← integral_symm, neg_zero]
  calc
    (∫ x in t..0, smoothTransition x) = ∫ _ in t..0, (0 : ℝ) := by
      apply integral_congr_Ioo_of_le ht
      exact fun _ hx => smoothTransition.zero_of_nonpos hx.2.le
    _ = 0 := by simp
lemma P_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P t ∧ P t ≤ t := by
  constructor
  · exact integral_nonneg_of_forall ht smoothTransition.nonneg
  · calc
      P t ≤ ∫ _ in 0..t, (1 : ℝ) := integral_mono ht
        (smoothTransition.continuous.intervalIntegrable 0 t) intervalIntegrable_const smoothTransition.le_one
      _ = t := by simp
lemma P_nonneg (t : ℝ) : 0 ≤ P t := by
  rcases le_total 0 t with ht | ht
  · exact (P_bounds ht).1
  · simp [P_zero ht]
lemma P_tail {t : ℝ} (ht : 1 ≤ t) : P t = P 1 + (t-1) := by
  have hh : (∫ x in 1..t, smoothTransition x) = t-1 := by
    calc
      (∫ x in 1..t, smoothTransition x) = ∫ _ in 1..t, (1 : ℝ) := by
        apply integral_congr_Ioo_of_le ht
        exact fun _ hx => smoothTransition.one_of_one_le hx.1.le
      _ = t-1 := by simp
  unfold P
  rw [← integral_add_adjacent_intervals (smoothTransition.continuous.intervalIntegrable 0 1)
    (smoothTransition.continuous.intervalIntegrable 1 t), hh]
lemma P_err (t : ℝ) : |P t - smoothTransition t * t| ≤ 1 := by
  by_cases h : t ≤ 0
  · simp [P_zero h, smoothTransition.zero_of_nonpos h]
  by_cases h' : 1 ≤ t
  · rw [P_tail h', smoothTransition.one_of_one_le h', one_mul, abs_le]
    have := P_bounds (by norm_num : (0 : ℝ) ≤ 1)
    constructor <;> linarith [this.1, this.2]
  · rw [abs_le]
    have hp := P_bounds (le_of_not_ge h)
    have ha := mul_nonneg (smoothTransition.nonneg t) (le_of_not_ge h)
    have hb := mul_le_of_le_one_left (le_of_not_ge h) (smoothTransition.le_one t)
    constructor <;> linarith [hp.1, hp.2, lt_of_not_ge h']
lemma P_lower (t : ℝ) : t - 1 ≤ P t := by
  by_cases h : 1 ≤ t
  · rw [P_tail h]; linarith [P_nonneg 1]
  · linarith [P_nonneg t]

noncomputable def lift (e : ℝ) (y h : ℝ → ℝ) (x : ℝ) := e * P ((h x-y x)/e)
noncomputable def up (e : ℝ) (y h : ℝ → ℝ) (x : ℝ) := y x + lift e y h x
noncomputable def dn (e : ℝ) (y h : ℝ → ℝ) (x : ℝ) := h x - lift e y h x
lemma lift_cd (e : ℝ) {y h : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Icc 0 B)) (hh : ContDiffOn ℝ 1 h (Icc 0 B)) :
    ContDiffOn ℝ 1 (lift e y h) (Icc 0 B) :=
  contDiffOn_const.mul (P_cd.contDiffOn.comp ((hh.sub hy).div_const e) (mapsTo_univ _ _))
lemma lift_lower {e : ℝ} (he : 0 < e) (y h : ℝ → ℝ) (x : ℝ) :
    h x-y x-e ≤ lift e y h x := by
  calc
    h x-y x-e = e * ((h x-y x)/e-1) := by field_simp
    _ ≤ lift e y h x := mul_le_mul_of_nonneg_left (P_lower ((h x-y x)/e)) he.le
lemma lift_boundary {e : ℝ} (he : 0 < e) {y h : ℝ → ℝ} (hy : y B = 0) (hh : 0 ≤ h B) :
    lift e y h B ≤ h B := by
  unfold lift
  rw [hy, sub_zero]
  exact (mul_le_mul_of_nonneg_left ((P_bounds (div_nonneg hh he.le)).2) he.le).trans_eq (by field_simp)
lemma F_smooth {e : ℝ} (he : 0 < e) {y h : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Icc 0 B)) (hh : ContDiffOn ℝ 1 h (Icc 0 B))
    {x : ℝ} (hx : x ∈ Ioo 0 B) :
    F (up e y h) x + F (dn e y h) x ≤ F y x + F h x + 2 * e * W x := by
  let t := (h x-y x)/e
  let u := smoothTransition t
  let v := lift e y h x - u*(h x-y x)
  have hd : HasDerivAt (lift e y h) (u * (D h x - D y x)) x := by
    have hh' := ((P_deriv t).comp x (((D_at hh hx).sub (D_at hy hx)).div_const e)).const_mul e
    change HasDerivAt (lift e y h) (e*(u*((D h x - D y x)/e))) x at hh'
    have heq : e*(u*((D h x - D y x)/e)) = u*(D h x - D y x) := by field_simp
    rwa [heq] at hh'
  have hz := (D_at hy hx).add hd
  have hm := (D_at hh hx).sub hd
  have hzd := hz.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Bpos x (Ioo_subset_Icc_self hx))
  have hmd := hm.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Bpos x (Ioo_subset_Icc_self hx))
  change D (up e y h) x = D y x + u * (D h x - D y x) at hzd
  change D (dn e y h) x = D h x - u * (D h x - D y x) at hmd
  have hv : |v| ≤ e := by
    have heq : v = e * (P t - u*t) := by dsimp [v,lift,t]; field_simp
    rw [heq, abs_mul, abs_of_pos he]
    simpa using mul_le_mul_of_nonneg_left (P_err t) he.le
  have h1 : up e y h x = (1-u)*y x + u*h x+v := by dsimp [up,v]; ring
  have h2 : dn e y h x = u*y x + (1-u)*h x-v := by dsimp [dn,v]; ring
  have h3 : D (up e y h) x = (1-u)*D y x+u*D h x := by rw [hzd]; ring
  have h4 : D (dn e y h) x = u*D y x+(1-u)*D h x := by rw [hmd]; ring
  have hr := R_smooth (y x) (D y x) (h x) (D h x) u v (smoothTransition.nonneg _) (smoothTransition.le_one _)
  rw [← h1, ← h2, ← h3, ← h4] at hr
  have hle := mul_le_mul_of_nonneg_left (show _ ≤ R (y x) (D y x) + R (h x) (D h x) + 2*e from
    hr.trans (by linarith)) (W_nonneg ⟨hx.1,hx.2.le⟩)
  dsimp [F]
  linarith [congrArg (fun t => B*t) hzd, congrArg (fun t => B*t) hmd]

noncomputable def r (K d x : ℝ) := 1 - (B-x+d)/K
noncomputable def s (K d x : ℝ) := sqrt (1 - r K d x ^ 2)
noncomputable def H (K d η x : ℝ) := η * exp (K * s K d x)
noncomputable def T (K d x : ℝ) := B - W x * r K d x
noncomputable def T1 (K d x : ℝ) := r K d x / sin x - W x / K
noncomputable def Q (K d x : ℝ) := W x * s K d x
lemma K_pos {M K : ℝ} (hM : 0 ≤ M) (hK : K = 32*(B+1)*(M+1)^2) : 0 < K := by
  have := Bpos
  rw [hK]
  positivity
lemma s_pos_arg {v : ℝ} (hv : 3/4 ≤ v) (hv' : v < 1) : 0 < 1-v^2 := by
  nlinarith [mul_pos (sub_pos.mpr hv') (show 0 < 1+v by linarith)]
lemma barrier_bounds {M K d : ℝ} (hM : 0 ≤ M) (hK : K = 32*(B+1)*(M+1)^2) (hd : 0 < d) (hd' : d ≤ 1)
    {x : ℝ} (hx : x ∈ Icc 0 B) :
    3/4 ≤ r K d x ∧ r K d x < 1 ∧ 0 < s K d x ∧ s K d x ≤ 1 ∧
    M * s K d x ≤ 1/4 ∧ M / K ≤ 1/4 := by
  have hB : 1 ≤ B+1 := by linarith [Bpos]
  have hM2 : 1 ≤ (M+1)^2 := by nlinarith
  have hKp := K_pos hM hK
  have hX : 0 < B-x+d := by linarith [hx.2]
  have hX' : B-x+d ≤ B+1 := by linarith [hx.1]
  have hfac : (B-x+d)/K * (32*(M+1)^2) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hKp, one_mul, hK]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hX' (by positivity : 0 ≤ 32*(M+1)^2)
  have hu : 0 ≤ (B-x+d)/K := (div_pos hX hKp).le
  have hr0 : 3/4 ≤ r K d x := by
    unfold r
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hM2)]
  have hr1 : r K d x < 1 := by unfold r; linarith [div_pos hX hKp]
  have hs0 := s_pos_arg hr0 hr1
  have hs : s K d x ^ 2 = 1 - r K d x ^ 2 := sq_sqrt hs0.le
  have hs1 : 0 < s K d x := sqrt_pos.2 hs0
  have hs2 : s K d x ≤ 1 := by nlinarith [sq_nonneg (r K d x)]
  have hm : (M+1)^2 * (s K d x)^2 ≤ 1/16 := by
    rw [hs]
    have hh : 1-r K d x^2 ≤ 2*((B-x+d)/K) := by unfold r; nlinarith [sq_nonneg ((B-x+d)/K)]
    have := mul_le_mul_of_nonneg_left hh (sq_nonneg (M+1))
    nlinarith
  have hm' : M * s K d x ≤ 1/4 := by
    rw [← mul_pow] at hm
    have hle : (M+1)*s K d x ≤ 1/4 := by nlinarith
    nlinarith
  refine ⟨hr0,hr1,hs1,hs2,hm',?_⟩
  apply (div_le_iff₀ hKp).2
  rw [hK]
  have hh : (M+1)^2 ≤ (B+1)*(M+1)^2 := by
    simpa using mul_le_mul_of_nonneg_right hB (sq_nonneg (M+1))
  nlinarith [sq_nonneg M]

lemma r_deriv (K d x : ℝ) : HasDerivAt (r K d) (1/K) x := by
  have hh := ((((hasDerivAt_id x).const_sub B).add_const d).div_const K).const_sub 1
  change HasDerivAt (r K d) (-(-1/K)) x at hh
  exact hh.congr_deriv (by ring)
lemma H_deriv {K d η x : ℝ} (hK : 0 < K) (hh : 0 < 1-r K d x^2) :
    HasDerivAt (H K d η) (-H K d η x * r K d x / s K d x) x := by
  have hs : 0 < s K d x := sqrt_pos.2 hh
  have hd1 := ((((r_deriv K d x).pow 2).const_sub 1).sqrt hh.ne').const_mul K
  have hd2 := hd1.exp.const_mul η
  change HasDerivAt (H K d η)
    (η * (exp (K*s K d x) * (K * (-(2 * r K d x ^ (2-1) * (1/K)) / (2 * s K d x))))) x at hd2
  refine hd2.congr_deriv ?_
  simp only [Nat.reduceSub, pow_one]
  unfold H
  field_simp [hK.ne', hs.ne']
lemma H_cd {K d η : ℝ} (hp : ∀ x ∈ Icc 0 B, 0 < 1-r K d x^2) :
    ContDiffOn ℝ 1 (H K d η) (Icc 0 B) := by
  unfold H
  refine contDiffOn_const.mul (Real.contDiff_exp.contDiffOn.comp ?_ (mapsTo_univ _ _))
  apply contDiffOn_const.mul
  unfold s
  have hcont : ContDiff ℝ 1 (fun x => 1 - r K d x ^ 2) := by unfold r; fun_prop
  exact hcont.contDiffOn.sqrt (fun x hx => (hp x hx).ne')
lemma H_vals {K d η x : ℝ} (hK : 0 < K) (hη : 0 < η) (hs : s K d x ≤ 1) :
    η ≤ H K d η x ∧ H K d η x ≤ η * exp K := by
  unfold H
  constructor
  · have hs0 : 0 ≤ s K d x := sqrt_nonneg _
    calc
      η = η * 1 := (mul_one _).symm
      _ ≤ η * exp (K * s K d x) := mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg hK.le hs0)) hη.le
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_of_le_one_right hK.le hs)) hη.le
lemma T_deriv {K d x : ℝ} (hx : x ∈ Ioc 0 B) : HasDerivAt (T K d) (T1 K d x) x := by
  have hh := ((W_deriv hx).mul (r_deriv K d x)).const_sub B
  change HasDerivAt (T K d) _ x at hh
  refine hh.congr_deriv ?_
  unfold T1
  ring
lemma T_gap {K d x M : ℝ} (hK : 0 < K) (hx : 0 < sin x) (hw : W x ≤ M)
    (hr : 3/4 ≤ r K d x) (hs : 0 ≤ s K d x) (hs' : M * s K d x ≤ 1/4)
    (hm : M/K ≤ 1/4) : Q K d x + 1/4 ≤ T1 K d x := by
  have h1 : W x * s K d x ≤ 1/4 := (mul_le_mul_of_nonneg_right hw hs).trans hs'
  have h2 : W x / K ≤ 1/4 := (div_le_div_of_nonneg_right hw hK.le).trans hm
  have h3 : r K d x ≤ r K d x / sin x := (le_div_iff₀ hx).2
    (mul_le_of_le_one_right (by linarith) (sin_le_one x))
  unfold Q T1
  linarith
lemma F_cmp {K d η x : ℝ} {m : ℝ → ℝ} (hw : 0 ≤ W x) (hη : 0 < η)
    (hr : 0 < 1-r K d x^2)
    (hD : D (H K d η) x = -H K d η x * r K d x / s K d x) :
    Q K d x * (m x - H K d η x) + T K d x * (D m x - D (H K d η) x) ≤
    F m x - F (H K d η) x := by
  have hs : 0 < s K d x := sqrt_pos.2 hr
  have hh : 0 ≤ H K d η x := mul_nonneg hη.le (exp_pos _).le
  let u := H K d η x / s K d x
  have h0 : H K d η x = u * s K d x := (div_mul_cancel₀ _ hs.ne').symm
  have h1 : D (H K d η) x = u * (-r K d x) := by rw [hD]; dsimp [u]; ring
  have hss : s K d x ^ 2 = 1-r K d x^2 := sq_sqrt hr.le
  have h2 : R (s K d x) (-r K d x) = 1 := by simp [R,hss]
  have h3 : R (H K d η x) (D (H K d η) x) = u := by
    rw [h1,h0,R_mul (div_nonneg hh hs.le),h2,mul_one]
  have h4 : m x * s K d x + D m x * (-r K d x) ≤ R (m x) (D m x) := by
    simpa [h2] using dot_le (m x) (D m x) (s K d x) (-r K d x)
  have h5 : H K d η x * s K d x + D (H K d η) x * (-r K d x) = u := by
    calc
      _ = u * (s K d x ^ 2 + r K d x ^ 2) := by rw [h1,h0]; ring
      _ = u := by rw [hss]; ring
  have h6 := mul_le_mul_of_nonneg_left h4 hw
  have h7 := congrArg (fun t => W x*t) h5
  unfold Q T F
  rw [h3]
  linarith

lemma calibrated {a : ℝ} {h m p pp q : ℝ → ℝ} (ha : a ∈ Ioo 0 B)
    (hm : ContDiffOn ℝ 1 m (Icc 0 B)) (hh : ContDiffOn ℝ 1 h (Icc 0 B))
    (hpc : ContinuousOn p (Icc a B)) (hppc : ContinuousOn pp (Icc a B))
    (hp : ∀ x ∈ Ioo a B, HasDerivAt p (pp x) x)
    (heq : m a = h a) (hmle : ∀ x ∈ Icc a B, m x ≤ h x)
    (hgap : ∀ x ∈ Ioo a B, q x + 1/4 ≤ pp x)
    (hcmp : ∀ x ∈ Ioo a B, q x * (m x - h x) + p x * (D m x - D h x) ≤ F m x - F h x) :
    (1/4) * (∫ x in a..B, h x - m x) - p B * (h B - m B) ≤
      (∫ x in a..B, F m x) - (∫ x in a..B, F h x) := by
  have hmi := F_subint hm ha.1.le ha.2.le le_rfl
  have hhi := F_subint hh ha.1.le ha.2.le le_rfl
  have hsub : Icc a B ⊆ Icc 0 B := Icc_subset_Icc_left ha.1.le
  have hg := (hm.continuousOn.sub hh.continuousOn).mono hsub
  have hg' := ((D_cont hm).sub (D_cont hh)).mono hsub
  let v : ℝ → ℝ := fun x => pp x * (m x - h x) + p x * (D m x - D h x)
  have hv : IntervalIntegrable v volume a B :=
    ((hppc.mul hg).add (hpc.mul hg')).intervalIntegrable_of_Icc ha.2.le
  have hv' : (∫ x in a..B, v x) = p B * (m B - h B) := by
    have he := integral_eq_sub_of_hasDerivAt_of_le ha.2.le (hpc.mul hg)
      (fun x hx => (hp x hx).mul ((D_at hm ⟨ha.1.trans hx.1,hx.2⟩).sub
        (D_at hh ⟨ha.1.trans hx.1,hx.2⟩))) hv
    simpa [heq] using he
  have hi : IntervalIntegrable (fun x => h x - m x) volume a B :=
    ((hh.continuousOn.sub hm.continuousOn).mono hsub).intervalIntegrable_of_Icc ha.2.le
  have hs := integral_mono_on_of_le_Ioo ha.2.le (hv.add (hi.const_mul (1/4))) (hmi.sub hhi) (fun x hx => by
    have h1 := hcmp x hx
    have h2 := mul_le_mul_of_nonpos_right (hgap x hx) (sub_nonpos.2 (hmle x (Ioo_subset_Icc_self hx)))
    change v x + 1/4*(h x-m x) ≤ F m x-F h x
    dsimp [v]
    linarith)
  rw [integral_add hv (hi.const_mul (1/4)), intervalIntegral.integral_const_mul, hv', integral_sub hmi hhi] at hs
  linarith

lemma left_exists {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 B)) (hy0 : y 0 = 1) :
    ∃ a ∈ Ioo 0 B, ∀ x ∈ Icc 0 a, (1/2 : ℝ) ≤ y x := by
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousWithinAt_iff.mp (hy 0 ⟨le_rfl,Bpos.le⟩)) (1/2) (by norm_num)
  let a := min δ B / 2
  have hap : 0 < a := half_pos (lt_min hδ Bpos)
  have haδ : a < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ Bpos)) (min_le_left _ _)
  have hab : a < B := lt_of_lt_of_le (half_lt_self (lt_min hδ Bpos)) (min_le_right _ _)
  refine ⟨a, ⟨hap,hab⟩, fun x hx => ?_⟩
  have hh := h (Icc_subset_Icc_right hab.le hx) (show dist x 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt haδ)
  rw [Real.dist_eq,hy0,abs_lt] at hh
  linarith [hh.1]
lemma right_exists {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 B)) (hyB : y B = 0)
    {a η : ℝ} (ha : a ∈ Ioo 0 B) (hη : 0 < η) :
    ∃ c ∈ Ioo a B, ∀ x ∈ Icc c B, y x ≤ η/2 := by
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousWithinAt_iff.mp (hy B ⟨Bpos.le,le_rfl⟩)) (η/2) (half_pos hη)
  let l := min δ (B-a)/2
  have hp : 0 < min δ (B-a) := lt_min hδ (sub_pos.mpr ha.2)
  have hla : l < B-a := (half_lt_self hp).trans_le (min_le_right _ _)
  have hlδ : l < δ := (half_lt_self hp).trans_le (min_le_left _ _)
  have hl : 0 < l := half_pos hp
  let c := B-l
  have hc : c ∈ Ioo a B := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  refine ⟨c,hc,fun x hx => ?_⟩
  have hxc : x ∈ Icc 0 B := ⟨ha.1.le.trans (hc.1.le.trans hx.1), hx.2⟩
  have hd : dist x B < δ := by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2)]
    have hcx := hx.1
    change B-l ≤ x at hcx
    linarith
  have hh := h hxc hd
  rw [Real.dist_eq,hyB,sub_zero,abs_lt] at hh
  exact hh.2.le
lemma integral_gap {a c g : ℝ} {f : ℝ → ℝ} (hc : c ∈ Ioo a B)
    (hf : ContinuousOn f (Icc a B)) (hn : ∀ x ∈ Icc a B, 0 ≤ f x)
    (hg : ∀ x ∈ Icc c B, g ≤ f x) :
    g * (B-c) ≤ ∫ x in a..B, f x := by
  have hcb := (hf.mono (Icc_subset_Icc_left hc.1.le)).intervalIntegrable_of_Icc (μ := volume) hc.2.le
  calc
    g * (B-c) = ∫ _ in c..B, g := by simp [mul_comm]
    _ ≤ ∫ x in c..B, f x := integral_mono_on hc.2.le intervalIntegrable_const hcb hg
    _ ≤ ∫ x in a..B, f x := by
      apply integral_mono_interval hc.1.le hc.2.le le_rfl _ (hf.intervalIntegrable_of_Icc (hc.1.trans hc.2).le)
      exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => hn x (Ioc_subset_Icc_self hx))
end Mo84406

open Mo84406
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_84406.main := by
  rintro ⟨y,⟨hy,hy0⟩,hyB,hmin⟩
  change y B = 0 at hyB
  obtain ⟨a,ha,hyL⟩ := left_exists hy.continuousOn hy0
  let M := W a
  have hM : 0 ≤ M := W_nonneg ⟨ha.1,ha.2.le⟩
  have hW (x : ℝ) (hx : x ∈ Icc a B) : W x ≤ M := W_anti ha.1 ⟨le_rfl,ha.2.le⟩ hx hx.1
  let K := 32*(B+1)*(M+1)^2
  have hK : 0 < K := K_pos hM rfl
  let η := 1/(4*exp K)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηmax : η * exp K = 1/4 := by dsimp [η]; field_simp
  obtain ⟨c,hc,hyR⟩ := right_exists hy.continuousOn hyB ha hη
  let L := (η/4)*(B-c)
  have hL : 0 < L := mul_pos (div_pos hη (by norm_num)) (sub_pos.mpr hc.2)
  let d := min 1 (K*L/(4*B))
  have hBp := Bpos
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ K*L/(4*B) := min_le_right _ _
  let h := H K d η
  have hbounds (x : ℝ) (hx : x ∈ Icc 0 B) := barrier_bounds hM (K := K) rfl hd hd1 hx
  have harg (x : ℝ) (hx : x ∈ Icc 0 B) : 0 < 1 - r K d x ^ 2 :=
    s_pos_arg (hbounds x hx).1 (hbounds x hx).2.1
  have hh : ContDiffOn ℝ 1 h (Icc 0 B) := H_cd harg
  have hvals (x : ℝ) (hx : x ∈ Icc 0 B) : η ≤ h x ∧ h x ≤ 1/4 := by
    rw [← hηmax]
    exact H_vals hK hη (hbounds x hx).2.2.2.1
  have hba : 0 < B-a := sub_pos.mpr ha.2
  let e := min (η/4) (L/(32*(M+1)*(B-a)))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have he1 : e ≤ η/4 := min_le_left _ _
  have he2 : 2*e*M*(B-a) ≤ L/16 := by
    have hv := (le_div_iff₀ (by positivity : 0 < 32*(M+1)*(B-a))).mp
      (min_le_right (η/4) (L/(32*(M+1)*(B-a))))
    change e * (32*(M+1)*(B-a)) ≤ L at hv
    nlinarith [mul_nonneg he.le hba.le]
  let z := up e y h
  let m := dn e y h
  have hz : ContDiffOn ℝ 1 z (Icc 0 B) := hy.add (lift_cd e hy hh)
  have hm : ContDiffOn ℝ 1 m (Icc 0 B) := hh.sub (lift_cd e hy hh)
  have hlift (x : ℝ) (hx : x ∈ Icc 0 a) : lift e y h x = 0 := by
    have h1 := (hvals x (Icc_subset_Icc_right ha.2.le hx)).2
    have h2 := hyL x hx
    unfold lift
    rw [P_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le), mul_zero]
  have hzL (x : ℝ) (hx : x ∈ Icc 0 a) : z x = y x := by
    change y x + lift e y h x = y x
    rw [hlift x hx, add_zero]
  have hmA : m a = h a := by
    change h a - lift e y h a = h a
    rw [hlift a ⟨ha.1.le,le_rfl⟩, sub_zero]
  have hl (x : ℝ) : 0 ≤ lift e y h x := mul_nonneg he.le (P_nonneg _)
  have hml (x : ℝ) : m x ≤ h x := sub_le_self _ (hl x)
  have hsub : Icc a B ⊆ Icc 0 B := Icc_subset_Icc_left ha.1.le
  have hI : L ≤ ∫ x in a..B, h x-m x := by
    refine integral_gap hc ((hh.continuousOn.sub hm.continuousOn).mono hsub)
      (fun x _ => sub_nonneg.mpr (hml x)) (fun x hx => ?_)
    have hh' := (hvals x ⟨ha.1.le.trans (hc.1.le.trans hx.1),hx.2⟩).1
    have hy' := hyR x hx
    have hl' := lift_lower he y h x
    change η/4 ≤ h x - (h x-lift e y h x)
    linarith
  have hTB : T K d B = B*d/K := by
    rw [T,W_B,r,sub_self,zero_add]
    ring
  have hTb : T K d B ≤ L/4 := by
    have hv := (le_div_iff₀ (by positivity : 0 < 4*B)).mp hd2
    rw [hTB,div_le_iff₀ hK]
    linarith
  have hpen : T K d B * (h B - m B) ≤ L/16 := by
    have hbb : 0 ≤ h B := hη.le.trans (hvals B ⟨Bpos.le,le_rfl⟩).1
    have hp := (lift_boundary he hyB hbb).trans (hvals B ⟨Bpos.le,le_rfl⟩).2
    have hp' : 0 ≤ T K d B := by rw [hTB]; positivity
    change T K d B * (h B-(h B-lift e y h B)) ≤ L/16
    rw [sub_sub_cancel]
    calc
      _ ≤ T K d B * (1/4) := mul_le_mul_of_nonneg_left hp hp'
      _ ≤ L/16 := by linarith [mul_le_mul_of_nonneg_right hTb (by norm_num : (0:ℝ) ≤ 1/4)]
  have hrc : Continuous (r K d) := by unfold r; fun_prop
  have hTc : ContinuousOn (T K d) (Icc a B) := continuousOn_const.sub ((W_cont ha.1).mul hrc.continuousOn)
  have hT1c : ContinuousOn (T1 K d) (Icc a B) :=
    (hrc.continuousOn.div continuous_sin.continuousOn (fun x hx => (trig ⟨ha.1.trans_le hx.1,hx.2⟩).1.ne')).sub
      ((W_cont ha.1).div_const K)
  have hcal := calibrated (q := Q K d) ha hm hh hTc hT1c
    (fun x hx => T_deriv ⟨ha.1.trans hx.1,hx.2.le⟩) hmA (fun x _ => hml x)
    (fun x hx => by
      obtain ⟨hr,_,hs,_,hs',hm'⟩ := hbounds x (hsub (Ioo_subset_Icc_self hx))
      exact T_gap hK (trig ⟨ha.1.trans hx.1,hx.2.le⟩).1 (hW x (Ioo_subset_Icc_self hx)) hr hs.le hs' hm')
    (fun x hx => by
      have hx' : x ∈ Ioo 0 B := ⟨ha.1.trans hx.1,hx.2⟩
      have hp := harg x (Ioo_subset_Icc_self hx')
      have hd' := (D_at hh hx').unique (H_deriv (η := η) hK hp)
      exact F_cmp (W_nonneg ⟨hx'.1,hx'.2.le⟩) hη hp hd')
  have hyi := F_subint hy ha.1.le ha.2.le le_rfl
  have hhi := F_subint hh ha.1.le ha.2.le le_rfl
  have hzi := F_subint hz ha.1.le ha.2.le le_rfl
  have hmi := F_subint hm ha.1.le ha.2.le le_rfl
  have hsum := integral_mono_on_of_le_Ioo ha.2.le (hzi.add hmi)
    ((hyi.add hhi).add (intervalIntegrable_const (c := 2*e*M))) (fun x hx => by
      have hv := F_smooth he hy hh ⟨ha.1.trans hx.1,hx.2⟩
      have hle := mul_le_mul_of_nonneg_left (hW x (Ioo_subset_Icc_self hx)) (by positivity : 0 ≤ 2*e)
      exact hv.trans (add_le_add_right hle _))
  rw [integral_add hzi hmi, integral_add (hyi.add hhi) intervalIntegrable_const,
    integral_add hyi hhi, intervalIntegral.integral_const] at hsum
  simp only [smul_eq_mul] at hsum
  have hstrict : (∫ x in a..B, F z x) < ∫ x in a..B, F y x := by
    linarith [hI,hpen,hcal,hsum,he2,hL]
  have hleft : (∫ x in 0..a, F z x) = ∫ x in 0..a, F y x := by
    apply integral_congr_Ioo_of_le ha.1.le
    intro x hx
    have hx' : x ∈ Ioo 0 B := ⟨hx.1,hx.2.trans ha.2⟩
    have hloc : z =ᶠ[𝓝 x] y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact hzL t (Ioo_subset_Icc_self ht)
    have hdx : D z x = D y x := by rw [← (D_at hz hx').deriv, ← (D_at hy hx').deriv, hloc.deriv_eq]
    simp only [F, hdx, hzL x (Ioo_subset_Icc_self hx)]
  have hminz := hmin (show z ∈ OMA.S_mo_84406.admissible from ⟨hz,(hzL 0 ⟨le_rfl,ha.1.le⟩).trans hy0⟩)
  change OMA.S_mo_84406.functional y ≤ OMA.S_mo_84406.functional z at hminz
  rw [F_eq hy,F_eq hz, ← integral_add_adjacent_intervals (F_subint hy le_rfl ha.1.le ha.2.le) hyi,
    ← integral_add_adjacent_intervals (F_subint hz le_rfl ha.1.le ha.2.le) hzi, hleft] at hminz
  exact (not_lt_of_ge (le_of_add_le_add_left hminz)) hstrict