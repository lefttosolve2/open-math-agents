import OMAStatements.S_mo_477841

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

namespace OMA.S_mo_477841
open Complex
open scoped ContDiff
noncomputable section

lemma gap_zero : gap 0 = 0 := by simp [gap]

lemma gap_deriv (t : ℝ) : HasDerivAt gap (Real.sqrt (1 + t ^ 2)) t := by
  have hc : Continuous (fun u : ℝ => Real.sqrt (1 + u ^ 2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma gap_smooth : ContDiff ℝ ∞ gap := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (gap_deriv t).differentiableAt, ?_⟩
  rw [show deriv gap = fun t : ℝ => Real.sqrt (1 + t ^ 2) from
    funext fun t => (gap_deriv t).deriv]
  exact ContDiff.sqrt (f := fun t : ℝ => 1 + t ^ 2) (by fun_prop)
    (fun t => by dsimp; positivity)

lemma gap_strictMono : StrictMono gap := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(gap_deriv t).deriv]
  positivity

/-- Since the frequency is at least one, the interval from -|s| to |s| suffices. -/
lemma gap_surjective : Function.Surjective gap := by
  have hd (t : ℝ) := (gap_deriv t).sub (hasDerivAt_id' t)
  have h : Monotone (fun t : ℝ => gap t - t) :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv.symm ▸ sub_nonneg.mpr
        (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg t))))
  intro s
  have hl := h (neg_nonpos.mpr (abs_nonneg s))
  have hr := h (abs_nonneg s)
  simp only [gap_zero, sub_zero] at hl hr
  have hs : s ∈ Set.Icc (gap (-|s|)) (gap |s|) :=
    ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc
    (neg_le_self (abs_nonneg s)) gap_smooth.continuous.continuousOn hs
  exact ⟨t, ht⟩

lemma clockInv_gap (t : ℝ) : clockInv (gap t) = t :=
  Function.leftInverse_invFun gap_strictMono.injective t

lemma gap_clockInv (s : ℝ) : gap (clockInv s) = s :=
  Function.rightInverse_invFun gap_surjective s

lemma clockInv_zero : clockInv 0 = 0 := by simpa [gap_zero] using clockInv_gap 0

lemma clockInv_smooth : ContDiff ℝ ∞ clockInv := by
  let e : ℝ ≃o ℝ :=
    { toEquiv := ⟨gap, clockInv, clockInv_gap, gap_clockInv⟩
      map_rel_iff' := gap_strictMono.le_iff_le }
  exact e.toHomeomorph.contDiff_symm_deriv
    (f' := fun t => Real.sqrt (1 + t ^ 2)) (fun t => by dsimp; positivity)
    gap_deriv gap_smooth

lemma clockInv_deriv (s : ℝ) :
    HasDerivAt clockInv (Real.sqrt (1 + (clockInv s) ^ 2))⁻¹ s :=
  HasDerivAt.of_local_left_inverse clockInv_smooth.continuous.continuousAt
    (gap_deriv (clockInv s)) (by positivity) (Filter.Eventually.of_forall gap_clockInv)

lemma dcp (t : ℝ) : HasDerivAt cp (turn t * cm t) t := by
  have h := (Real.hasDerivAt_arctan t).div_const 2
  refine (h.cos.add h.sin).ofReal_comp.congr_deriv ?_
  unfold cm turn
  norm_cast
  field_simp
  ring

lemma dcm (t : ℝ) : HasDerivAt cm (-(turn t * cp t)) t := by
  have h := (Real.hasDerivAt_arctan t).div_const 2
  refine (h.cos.sub h.sin).ofReal_comp.congr_deriv ?_
  unfold cp turn
  norm_cast
  field_simp
  ring

lemma eigenP (t : ℝ) : ((speed t : ℂ) + t) * cm t = cp t := by
  unfold cm cp
  norm_cast
  let a := Real.arctan t / 2
  have h : 2 * a = Real.arctan t := by unfold a; ring
  have hs : 2 * Real.sin a * Real.cos a * speed t = t := by
    rw [← Real.sin_two_mul, h, Real.sin_arctan, speed, div_mul_cancel₀ _ (by positivity)]
  have hc : (2 * Real.cos a ^ 2 - 1) * speed t = 1 := by
    rw [← Real.cos_two_mul, h, Real.cos_arctan, speed, div_mul_cancel₀ _ (by positivity)]
  have hunit := Real.sin_sq_add_cos_sq a
  change (speed t + t) * (Real.cos a - Real.sin a) = Real.cos a + Real.sin a
  linear_combination (Real.sin a - Real.cos a) * hs + (Real.cos a + Real.sin a) * hc -
    (2 * speed t * Real.cos a) * hunit

lemma eigenM (t : ℝ) : ((speed t : ℂ) - t) * cp t = cm t := by
  have h : ((speed t : ℂ) - t) * ((speed t : ℂ) + t) = 1 := by
    rw [mul_comm, ← sq_sub_sq]
    norm_cast
    rw [speed, Real.sq_sqrt (by positivity)]
    ring
  rw [← eigenP, ← mul_assoc, h, one_mul]

lemma trig_sq (t : ℝ) : cp t ^ 2 + cm t ^ 2 = 2 := by
  unfold cp cm
  norm_cast
  linear_combination 2 * Real.sin_sq_add_cos_sq (Real.arctan t / 2)

lemma cp_bound (t : ℝ) : ‖cp t‖ ≤ 2 := by
  unfold cp
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (by
    linarith [Real.abs_cos_le_one (Real.arctan t / 2), Real.abs_sin_le_one (Real.arctan t / 2)])

lemma cm_bound (t : ℝ) : ‖cm t‖ ≤ 2 := by
  unfold cm
  rw [Complex.norm_real, Real.norm_eq_abs, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith [Real.abs_cos_le_one (Real.arctan t / 2), Real.abs_sin_le_one (Real.arctan t / 2)]
def rotU (ξ : ℝ) (x y : ℝ → ℂ) (t : ℝ) : ℂ :=
  wave ξ t * (cm t * x t + cp t * y t) / 2
def rotV (ξ : ℝ) (x y : ℝ → ℂ) (t : ℝ) : ℂ :=
  wave ξ t * (-cp t * x t + cm t * y t) / 2
lemma wave_deriv (ξ t : ℝ) :
    HasDerivAt (wave ξ) (wave ξ t * (-I * ξ * t)) t := by
  have h := (((((hasDerivAt_id' t).ofReal_comp).pow 2).const_mul (-I * ξ)).div_const 2).cexp
  refine h.congr_deriv ?_
  unfold wave
  simp only [Pi.pow_apply]
  push_cast
  ring

lemma wave_norm (ξ t : ℝ) : ‖wave ξ t‖ = 1 := by
  unfold wave
  rw [show -I * ξ * (t:ℂ)^2 / 2 = ((↑(-ξ * t^2 / 2 : ℝ)) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

lemma rotU_deriv (ξ : ℝ) (x y : ℝ → ℂ) (t : ℝ)
    (hx : HasDerivAt x (I * ξ * y t) t)
    (hy : HasDerivAt y (I * ξ * (x t + 2 * t * y t)) t) :
    HasDerivAt (rotU ξ x y)
      (I * ξ * speed t * rotU ξ x y t + turn t * rotV ξ x y t) t := by
  have h := ((wave_deriv ξ t).mul (((dcm t).mul hx).add ((dcp t).mul hy))).div_const 2
  refine h.congr_deriv ?_
  unfold rotU rotV
  simp only [Pi.add_apply, Pi.mul_apply]
  linear_combination -(wave ξ t * I * ξ * x t / 2) * eigenP t -
    (wave ξ t * I * ξ * y t / 2) * eigenM t

lemma rotV_deriv (ξ : ℝ) (x y : ℝ → ℂ) (t : ℝ)
    (hx : HasDerivAt x (I * ξ * y t) t)
    (hy : HasDerivAt y (I * ξ * (x t + 2 * t * y t)) t) :
    HasDerivAt (rotV ξ x y)
      (-I * ξ * speed t * rotV ξ x y t - turn t * rotU ξ x y t) t := by
  have h := ((wave_deriv ξ t).mul (((dcp t).neg.mul hx).add ((dcm t).mul hy))).div_const 2
  refine h.congr_deriv ?_
  unfold rotU rotV
  try simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
  linear_combination -(wave ξ t * I * ξ * x t / 2) * eigenM t +
    (wave ξ t * I * ξ * y t / 2) * eigenP t

lemma coupling_smooth : ContDiff ℝ ∞ coupling := by
  have h := clockInv_smooth
  unfold coupling speed turn
  have : ContDiff ℝ ∞ (fun s => 1 + (clockInv s)^2) := by fun_prop
  exact (contDiff_const.div (contDiff_const.mul this) (fun s => by dsimp; positivity)).div
    (this.sqrt (fun s => by dsimp; positivity)) (fun s => by dsimp; positivity)

lemma recover (ξ : ℝ) (x y : ℝ → ℂ) (t : ℝ) :
    cm t * rotU ξ x y t - cp t * rotV ξ x y t = wave ξ t * x t := by
  unfold rotU rotV
  linear_combination (wave ξ t * x t / 2) * trig_sq t

end
end OMA.S_mo_477841
namespace OMA.S_mo_477841
open scoped ContDiff
noncomputable section

private lemma wkb_primitive (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (c : ℂ) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ g 0 = c ∧ ∀ t, HasDerivAt g (f t) t := by
  let g (t : ℝ) := (∫ x in (0:ℝ)..t, f x) + c
  have hg (t : ℝ) : HasDerivAt g (f t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right
      (hf.continuous.intervalIntegrable 0 t) (hf.continuous.stronglyMeasurableAtFilter _ _)
      hf.continuous.continuousAt).add_const c
  refine ⟨g, contDiff_infty_iff_deriv.mpr ⟨fun t => (hg t).differentiableAt, ?_⟩,
    by simp [g], hg⟩
  rwa [show deriv g = f from funext fun t => (hg t).deriv]

private structure WkbLevel (q : ℝ → ℝ) where
  a : ℝ → ℂ
  b : ℝ → ℂ
  c : ℝ → ℂ
  d : ℝ → ℂ
  sa : ContDiff ℝ ∞ a
  sb : ContDiff ℝ ∞ b
  sc : ContDiff ℝ ∞ c
  sd : ContDiff ℝ ∞ d
  da (s : ℝ) : HasDerivAt a ((q s : ℂ) * b s) s
  dd (s : ℝ) : HasDerivAt d (-((q s : ℂ) * c s)) s

private lemma wkb_step (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (x : WkbLevel q) :
    ∃ y : WkbLevel q, y.a 0 + y.c 0 = 0 ∧ y.b 0 + y.d 0 = 0 ∧
      (∀ s, HasDerivAt x.b (-2 * Complex.I * y.b s - (q s : ℂ) * x.a s) s) ∧
      (∀ s, HasDerivAt x.c (2 * Complex.I * y.c s + (q s : ℂ) * x.d s) s) := by
  have hq' : ContDiff ℝ ∞ (fun s => (q s : ℂ)) := Complex.ofRealCLM.contDiff.comp hq
  let b (s : ℝ) := (Complex.I / 2) * (deriv x.b s + (q s : ℂ) * x.a s)
  let c (s : ℝ) := (-Complex.I / 2) * (deriv x.c s - (q s : ℂ) * x.d s)
  obtain ⟨db,sdb⟩ := contDiff_infty_iff_deriv.mp x.sb
  obtain ⟨dc,sdc⟩ := contDiff_infty_iff_deriv.mp x.sc
  have sb : ContDiff ℝ ∞ b := contDiff_const.mul (sdb.add (hq'.mul x.sa))
  have sc : ContDiff ℝ ∞ c := contDiff_const.mul (sdc.sub (hq'.mul x.sd))
  obtain ⟨a,sa,a0,da⟩ := wkb_primitive _ (hq'.mul sb) (-c 0)
  obtain ⟨d,sd,d0,dd⟩ := wkb_primitive _ (hq'.mul sc).neg (-b 0)
  refine ⟨⟨a,b,c,d,sa,sb,sc,sd,da,dd⟩, ?_, ?_, ?_, ?_⟩
  · exact show a 0 + c 0 = 0 by rw [a0, neg_add_cancel]
  · exact show b 0 + d 0 = 0 by rw [d0, add_neg_cancel]
  · intro s
    have h : -2 * Complex.I * b s - (q s : ℂ) * x.a s = deriv x.b s := by
      unfold b
      linear_combination -(deriv x.b s + (q s : ℂ) * x.a s) * Complex.I_sq
    exact h.symm ▸ (db s).hasDerivAt
  · intro s
    have h : 2 * Complex.I * c s + (q s : ℂ) * x.d s = deriv x.c s := by
      unfold c
      linear_combination -(deriv x.c s - (q s : ℂ) * x.d s) * Complex.I_sq
    exact h.symm ▸ (dc s).hasDerivAt

theorem wkb_exists (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (U0 V0 : ℂ) :
    Nonempty (WKB q U0 V0) := by
  let start : WkbLevel q :=
    ⟨fun _ => U0, fun _ => 0, fun _ => 0, fun _ => V0,
      contDiff_const, contDiff_const, contDiff_const, contDiff_const,
      fun s => by simpa using hasDerivAt_const (x := s) U0,
      fun s => by simpa using hasDerivAt_const (x := s) V0⟩
  let next (x : WkbLevel q) := Classical.choose (wkb_step q hq x)
  let w (n : ℕ) : WkbLevel q := Nat.rec (motive := fun _ => WkbLevel q) start (fun _ x => next x) n
  have hw (n : ℕ) := Classical.choose_spec (wkb_step q hq (w n))
  exact ⟨{
    a := fun n => (w n).a
    b := fun n => (w n).b
    c := fun n => (w n).c
    d := fun n => (w n).d
    smooth_a := fun n => (w n).sa
    smooth_b := fun n => (w n).sb
    smooth_c := fun n => (w n).sc
    smooth_d := fun n => (w n).sd
    a_zero := fun _ => rfl
    b_zero := fun _ => rfl
    c_zero := fun _ => rfl
    d_zero := fun _ => rfl
    init_U := fun n => (hw n).1
    init_V := fun n => (hw n).2.1
    da := fun n => (w n).da
    db := fun n => (hw n).2.2.1
    dc := fun n => (hw n).2.2.2
    dd := fun n => (w n).dd
  }⟩

end
end OMA.S_mo_477841

namespace OMA.S_mo_477841

open Set MeasureTheory

private lemma frequency_cancellation (u v r s : ℂ) (ξ q : ℝ) :
    2 * inner ℝ u (Complex.I * ξ * u + q * v + r) +
    2 * inner ℝ v (-Complex.I * ξ * v - q * u + s) =
    2 * (inner ℝ u r + inner ℝ v s) := by
  simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

private lemma energy_deriv_bound (u v r s : ℂ) (c : ℝ) (hc : 0 < c) :
    ‖2 * (inner ℝ u r + inner ℝ v s) /
      (2 * Real.sqrt (‖u‖^2 + ‖v‖^2 + c^2))‖ ≤ ‖r‖ + ‖s‖ := by
  have hu : ‖u‖ ≤ Real.sqrt (‖u‖^2 + ‖v‖^2 + c^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖v‖])
  have hv : ‖v‖ ≤ Real.sqrt (‖u‖^2 + ‖v‖^2 + c^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖u‖])
  have hr := (norm_inner_le_norm (𝕜 := ℝ) u r).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg r))
  have hs := (norm_inner_le_norm (𝕜 := ℝ) v s).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg s))
  rw [norm_div, norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [norm_add_le (inner ℝ u r) (inner ℝ v s)]

/-- A bound for the error on both sides of the initial point, independent of
the real oscillation frequency and of the real coupling coefficient. -/
theorem uniform_error (u v r s : ℝ → ℂ) (q : ℝ → ℝ) (ξ T M : ℝ) (hT : 0 ≤ T)
    (hu : ∀ t, HasDerivAt u (Complex.I * ξ * u t + q t * v t + r t) t)
    (hv : ∀ t, HasDerivAt v (-Complex.I * ξ * v t - q t * u t + s t) t)
    (hr : Continuous r) (hs : Continuous s) (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hM : ∀ t ∈ Set.Icc (-T) T, ‖r t‖ + ‖s t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : ‖u t‖ + ‖v t‖ ≤ 2 * T * M := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hM0 : 0 ≤ M := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hM 0 h0)
  have hbound : Real.sqrt (‖u t‖^2 + ‖v t‖^2) ≤ M * T := by
    apply le_of_forall_pos_le_add
    intro c hc
    let E (x : ℝ) := ‖u x‖^2 + ‖v x‖^2 + c^2
    let D (x : ℝ) := 2 * (inner ℝ (u x) (r x) + inner ℝ (v x) (s x)) / (2 * Real.sqrt (E x))
    have hE (x : ℝ) : 0 < E x := by unfold E; positivity
    have hD (x : ℝ) : HasDerivAt (fun y => Real.sqrt (E y)) (D x) x := by
      have h := (((hu x).norm_sq.add (hv x).norm_sq).add_const (c^2)).sqrt (hE x).ne'
      rw [frequency_cancellation] at h
      exact h
    have hcD : Continuous D := by
      unfold D
      apply Continuous.div
      · fun_prop
      · unfold E; fun_prop
      · intro x; have := hE x; positivity
    have hl := intervalIntegral.norm_integral_le_of_norm_le_const (f := D) (a := 0) (b := t)
      (C := M) (fun x hx => (energy_deriv_bound (u x) (v x) (r x) (s x) c hc).trans
        (hM x (uIcc_subset_Icc h0 ht (uIoc_subset_uIcc hx))))
    have ha : Real.sqrt (E 0) = c := by simp [E, hu0, hv0, Real.sqrt_sq hc.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
        (hcD.intervalIntegrable 0 t), ha, sub_zero, Real.norm_eq_abs] at hl
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg c))).trans
      (sub_le_iff_le_add.mp ((le_abs_self _).trans
        (hl.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hM0))))
  have hu' : ‖u t‖ ≤ M * T :=
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans hbound
  have hv' : ‖v t‖ ≤ M * T :=
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans hbound
  linarith

end OMA.S_mo_477841

namespace OMA.S_mo_477841

open scoped ContDiff

namespace WKB

noncomputable section

open Complex

variable {q : ℝ → ℝ} {U0 V0 : ℂ} (W : WKB q U0 V0)

def resU (ξ : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  ((ξ : ℂ)⁻¹)^n * (exp (-I * ξ * s) * (2 * I * W.c (n+1) s))

def resV (ξ : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  ((ξ : ℂ)⁻¹)^n * (exp (I * ξ * s) * (-2 * I * W.b (n+1) s))

private lemma basis_exp_deriv (u : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => exp (u * t)) (exp (u * s) * u) s := by
  simpa using (((hasDerivAt_id' s).ofReal_comp.const_mul u).cexp)

private lemma trialU_succ (ξ : ℝ) (n : ℕ) : W.trialU ξ (n+1) =
    fun s => W.trialU ξ n s + ((ξ : ℂ)⁻¹)^(n+1) *
      (exp (I * ξ * s) * W.a (n+1) s + exp (-I * ξ * s) * W.c (n+1) s) := by
  funext s
  exact Finset.sum_range_succ _ (n+1)

lemma trialU_zero (ξ : ℝ) (n : ℕ) : W.trialU ξ n 0 = U0 := by
  induction n with
  | zero => simp [trialU, W.a_zero, W.c_zero]
  | succ n ih => simp [W.trialU_succ ξ n, ih, W.init_U]

private lemma trialV_succ (ξ : ℝ) (n : ℕ) : W.trialV ξ (n+1) =
    fun s => W.trialV ξ n s + ((ξ : ℂ)⁻¹)^(n+1) *
      (exp (I * ξ * s) * W.b (n+1) s + exp (-I * ξ * s) * W.d (n+1) s) := by
  funext s
  exact Finset.sum_range_succ _ (n+1)

lemma trialV_zero (ξ : ℝ) (n : ℕ) : W.trialV ξ n 0 = V0 := by
  induction n with
  | zero => simp [trialV, W.b_zero, W.d_zero]
  | succ n ih => simp [W.trialV_succ ξ n, ih, W.init_V]

lemma trialU_deriv (ξ : ℝ) (hξ : ξ ≠ 0) (n : ℕ) (s : ℝ) :
    HasDerivAt (W.trialU ξ n)
      (I * ξ * W.trialU ξ n s + q s * W.trialV ξ n s + W.resU ξ n s) s := by
  have hd (j : ℕ) := (((basis_exp_deriv (I * ξ) s).fun_mul (W.da j s)).fun_add
    ((basis_exp_deriv (-I * ξ) s).fun_mul (W.dc j s))).const_mul (((ξ : ℂ)⁻¹)^j)
  induction n with
  | zero =>
    unfold trialU trialV
    simp only [Nat.zero_add, Finset.sum_range_one]
    refine (hd 0).congr_deriv ?_
    simp only [resU, W.c_zero]
    ring
  | succ n ih =>
    rw [W.trialU_succ, W.trialV_succ]
    refine (ih.fun_add (hd (n+1))).congr_deriv ?_
    have hc : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hξ
    simp only [resU, pow_succ]
    field_simp
    ring

lemma trialV_deriv (ξ : ℝ) (hξ : ξ ≠ 0) (n : ℕ) (s : ℝ) :
    HasDerivAt (W.trialV ξ n)
      (-I * ξ * W.trialV ξ n s - q s * W.trialU ξ n s + W.resV ξ n s) s := by
  have hd (j : ℕ) := (((basis_exp_deriv (I * ξ) s).fun_mul (W.db j s)).fun_add
    ((basis_exp_deriv (-I * ξ) s).fun_mul (W.dd j s))).const_mul (((ξ : ℂ)⁻¹)^j)
  induction n with
  | zero =>
    unfold trialU trialV
    simp only [Nat.zero_add, Finset.sum_range_one]
    refine (hd 0).congr_deriv ?_
    simp only [resV, W.b_zero]
    ring
  | succ n ih =>
    rw [W.trialU_succ, W.trialV_succ]
    refine (ih.fun_add (hd (n+1))).congr_deriv ?_
    have hc : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hξ
    simp only [resV, pow_succ]
    field_simp
    ring

theorem trial_control (T : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, 0 < ξ → ∀ t ∈ Set.Icc (-T) T,
      ‖W.trialU ξ (n+1) t - W.trialU ξ n t‖ + ‖W.trialV ξ (n+1) t - W.trialV ξ n t‖ ≤
        M * (ξ⁻¹)^(n+1) := by
  let F (t : ℝ) := (‖W.a (n+1) t‖ + ‖W.c (n+1) t‖) + (‖W.b (n+1) t‖ + ‖W.d (n+1) t‖)
  have hF : Continuous F :=
    (((W.smooth_a _).continuous.norm).add (W.smooth_c _).continuous.norm).add
      (((W.smooth_b _).continuous.norm).add (W.smooth_d _).continuous.norm)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).bddAbove_image hF.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun ξ hξ t ht => ?_⟩
  have hE : ‖exp (I * ξ * t)‖ = 1 := by simp [norm_exp, mul_re, mul_im]
  have hF' : ‖exp (-I * ξ * t)‖ = 1 := by simp [norm_exp, mul_re, mul_im]
  rw [W.trialU_succ, W.trialV_succ]
  simp only [add_sub_cancel_left, norm_mul, norm_pow, norm_inv, norm_real, Real.norm_eq_abs,
    abs_of_pos hξ, ← mul_add]
  rw [mul_comm (max M 0)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)) ?_
  simp only [norm_mul, hE, hF', one_mul]
  exact le_trans (hM (Set.mem_image_of_mem F ht)) (le_max_left _ _)

theorem residual_control (T : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, 0 < ξ →
    Continuous (W.resU ξ n) ∧ Continuous (W.resV ξ n) ∧
    ∀ t ∈ Set.Icc (-T) T, ‖W.resU ξ n t‖ + ‖W.resV ξ n t‖ ≤ M * (ξ⁻¹)^n := by
  have hb := (W.smooth_b (n+1)).continuous
  have hc := (W.smooth_c (n+1)).continuous
  let F (t : ℝ) := 2 * ‖W.c (n+1) t‖ + 2 * ‖W.b (n+1) t‖
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -T) (b := T)).bddAbove_image hF.continuousOn
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro ξ hξ
  refine ⟨by unfold resU; fun_prop, by unfold resV; fun_prop, ?_⟩
  intro t ht
  calc
    _ = F t * (ξ⁻¹)^n := by
      simp [resU, resV, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
        Real.norm_eq_abs, abs_of_pos hξ, F]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((show F t ≤ M from hM ⟨t,ht,rfl⟩).trans (le_max_right _ _)) (by positivity)

end
end WKB
end OMA.S_mo_477841
namespace OMA.S_mo_477841

variable {q : ℝ → ℝ} {U0 V0 : ℂ}

/-- Use the energy estimate for one more term than requested, then remove that
term by the triangle inequality. The constant is independent of frequency. -/
theorem WKB.approx (W : WKB q U0 V0) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, 0 < ξ → ∀ u v : ℝ → ℂ, u 0 = U0 → v 0 = V0 →
      (∀ t, HasDerivAt u (Complex.I * ξ * u t + q t * v t) t) →
      (∀ t, HasDerivAt v (-Complex.I * ξ * v t - q t * u t) t) →
      ∀ t ∈ Set.Icc (-T) T, ‖u t - W.trialU ξ n t‖ + ‖v t - W.trialV ξ n t‖ ≤
        M * (ξ⁻¹)^(n+1) := by
  obtain ⟨R, hR, hr⟩ := W.residual_control T (n+1)
  obtain ⟨B, hB, hb⟩ := W.trial_control T n
  refine ⟨2 * T * R + B, by positivity, ?_⟩
  intro ξ hξ u v hu0 hv0 hu hv t ht
  obtain ⟨hrU, hrV, hres⟩ := hr ξ hξ
  have err : ‖W.trialU ξ (n+1) t - u t‖ + ‖W.trialV ξ (n+1) t - v t‖ ≤
      2 * T * (R * (ξ⁻¹)^(n+1)) := by
    refine uniform_error (fun x ↦ W.trialU ξ (n+1) x - u x)
      (fun x ↦ W.trialV ξ (n+1) x - v x) (W.resU ξ (n+1)) (W.resV ξ (n+1))
      q ξ T _ hT ?_ ?_ hrU hrV ?_ ?_ hres t ht
    · intro x
      refine ((W.trialU_deriv ξ hξ.ne' (n+1) x).fun_sub (hu x)).congr_deriv ?_
      ring
    · intro x
      refine ((W.trialV_deriv ξ hξ.ne' (n+1) x).fun_sub (hv x)).congr_deriv ?_
      ring
    · simp [W.trialU_zero, hu0]
    · simp [W.trialV_zero, hv0]
  have triangle (a b c : ℂ) : ‖a - c‖ ≤ ‖b - a‖ + ‖b - c‖ := by
    rw [norm_sub_rev b a]
    simpa only [dist_eq_norm] using dist_triangle a b c
  refine (add_le_add (triangle (u t) (W.trialU ξ (n+1) t) (W.trialU ξ n t))
    (triangle (v t) (W.trialV ξ (n+1) t) (W.trialV ξ n t))).trans ?_
  linarith only [err, hb ξ hξ t ht]

end OMA.S_mo_477841

open OMA.S_mo_477841 Complex

theorem OMA.solution : type_of% @OMA.S_mo_477841.main := by
  obtain ⟨W⟩ := wkb_exists coupling coupling_smooth (1/2) (-1/2)
  refine ⟨W, ?_⟩
  intro T hT n
  let R := |gap (-T)| + |gap T|
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨M, hM, herr⟩ := W.approx R hR n
  refine ⟨2*M, by positivity, ?_⟩
  intro ξ hξ x y hx hy dx dy t ht
  let u := rotU ξ x y ∘ clockInv
  let v := rotV ξ x y ∘ clockInv
  have hu : u 0 = 1/2 := by simp [u, clockInv_zero, rotU, cm, cp, wave, hx, hy]
  have hv : v 0 = -1/2 := by simp [v, clockInv_zero, rotV, cm, cp, wave, hx, hy]
  have hs (s : ℝ) : (speed (clockInv s) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by unfold speed; positivity)
  have du (s : ℝ) : HasDerivAt u (I * ξ * u s + coupling s * v s) s := by
    refine ((rotU_deriv ξ x y (clockInv s) (dx _) (dy _)).scomp s
      (clockInv_deriv s)).congr_deriv ?_
    rw [Complex.real_smul]
    simp only [coupling, u, v, Function.comp_apply, ofReal_div, ofReal_inv]
    change (↑(speed (clockInv s)) : ℂ)⁻¹ * _ = _
    field_simp [hs s]
  have dv (s : ℝ) : HasDerivAt v (-I * ξ * v s - coupling s * u s) s := by
    refine ((rotV_deriv ξ x y (clockInv s) (dx _) (dy _)).scomp s
      (clockInv_deriv s)).congr_deriv ?_
    rw [Complex.real_smul]
    simp only [coupling, u, v, Function.comp_apply, ofReal_div, ofReal_inv]
    change (↑(speed (clockInv s)) : ℂ)⁻¹ * _ = _
    field_simp [hs s]
  have hgap : gap t ∈ Set.Icc (-R) R := by
    constructor
    · exact le_trans (by unfold R; linarith [neg_abs_le (gap (-T)), abs_nonneg (gap T)])
        (gap_strictMono.monotone ht.1)
    · exact le_trans (gap_strictMono.monotone ht.2)
        (by unfold R; linarith [le_abs_self (gap T), abs_nonneg (gap (-T))])
  have bound := herr ξ hξ u v hu hv du dv (gap t) hgap
  simp only [u, v, Function.comp_apply, clockInv_gap] at bound
  rw [← recover ξ x y t, show ∀ a b c d : ℂ, cm t * a - cp t * b -
    (cm t * c - cp t * d) = cm t * (a-c) - cp t * (b-d) from fun _ _ _ _ => by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (cm_bound t) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (cp_bound t) (norm_nonneg _))).trans ?_
  linarith only [bound]
