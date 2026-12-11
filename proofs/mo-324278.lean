import OMAStatements.S_mo_324278
import Mathlib

namespace OMA.P324278
open OMA.S_mo_324278 Real intervalIntegral

lemma deriv_eq {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) : deriv f = f' :=
  funext fun x => (hf x).deriv

lemma slOp_eq (h : ℝ) {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) :
    slOp h f x = -f'' x + h * Real.sin x * f' x := by
  unfold slOp; rw [deriv_eq hf, deriv_eq hf']

lemma schr_eq (h : ℝ) {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) :
    schrodingerOp h f x = -f'' x + (h / 4) * (h * (Real.sin x) ^ 2 - 2 * Real.cos x) * f x := by
  unfold schrodingerOp; rw [deriv_eq hf, deriv_eq hf']

/-- weight derivative -/
lemma hasDerivAt_w (h x : ℝ) :
    HasDerivAt (slWeight h) (-(h * Real.sin x) * slWeight h x) x := by
  have := ((hasDerivAt_cos x).const_mul h).exp
  unfold slWeight
  convert this using 1; ring

/-- `E t = exp ((c) * cos t)` derivatives -/
lemma hasDerivAt_E (c x : ℝ) :
    HasDerivAt (fun t => Real.exp (c * Real.cos t))
      (Real.exp (c * Real.cos x) * (-(c * Real.sin x))) x := by
  have := ((hasDerivAt_cos x).const_mul c).exp
  convert this using 1; ring

lemma hasDerivAt_E' (c x : ℝ) :
    HasDerivAt (fun t => Real.exp (c * Real.cos t) * (-(c * Real.sin t)))
      (Real.exp (c * Real.cos x) * (c ^ 2 * Real.sin x ^ 2 - c * Real.cos x)) x := by
  have h1 := hasDerivAt_E c x
  have h2 : HasDerivAt (fun t => -(c * Real.sin t)) (-(c * Real.cos x)) x :=
    ((hasDerivAt_sin x).const_mul c).neg
  exact (h1.mul h2).congr_deriv (by ring)

lemma part1 (h : ℝ) (f f' f'' g g' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hc'' : Continuous f'') (hcg' : Continuous g') (h1 : f' (-Real.pi) = 0)
    (h2 : f' Real.pi = 0) :
    (∫ x in (-Real.pi)..Real.pi, slOp h f x * g x * slWeight h x) =
      ∫ x in (-Real.pi)..Real.pi, f' x * g' x * slWeight h x := by
  have hcf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hcw : Continuous (slWeight h) := by unfold slWeight; fun_prop
  have hF : ∀ x, HasDerivAt (fun t => f' t * slWeight h t)
      (f'' x * slWeight h x + f' x * (-(h * Real.sin x) * slWeight h x)) x :=
    fun x => (hf' x).mul (hasDerivAt_w h x)
  have ibp := integral_mul_deriv_eq_deriv_mul (a := -Real.pi) (b := Real.pi)
    (fun x _ => hg x) (fun x _ => hF x) (hcg'.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [h1, h2] at ibp
  simp only [zero_mul, mul_zero, sub_zero] at ibp
  have e1 : (fun x => slOp h f x * g x * slWeight h x) =
      fun x => -(g x * (f'' x * slWeight h x + f' x * (-(h * Real.sin x) * slWeight h x))) := by
    funext x; rw [slOp_eq h hf hf' x]; ring
  rw [e1, intervalIntegral.integral_neg, ibp]
  simp only [neg_neg, zero_sub]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  ring

lemma part2a (h : ℝ) (f f' f'' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) :
    schrodingerOp h (liouvilleMap h f) x = Real.exp ((h / 2) * Real.cos x) * slOp h f x := by
  set c := h / 2
  have d1 : ∀ x, HasDerivAt (liouvilleMap h f)
      (Real.exp (c * Real.cos x) * (-(c * Real.sin x)) * f x +
        Real.exp (c * Real.cos x) * f' x) x := by
    intro x; unfold liouvilleMap
    exact (hasDerivAt_E c x).mul (hf x)
  have d2 : ∀ x, HasDerivAt (fun x => Real.exp (c * Real.cos x) * (-(c * Real.sin x)) * f x +
        Real.exp (c * Real.cos x) * f' x)
      (Real.exp (c * Real.cos x) * (c ^ 2 * Real.sin x ^ 2 - c * Real.cos x) * f x +
        Real.exp (c * Real.cos x) * (-(c * Real.sin x)) * f' x +
        (Real.exp (c * Real.cos x) * (-(c * Real.sin x)) * f' x +
          Real.exp (c * Real.cos x) * f'' x)) x := by
    intro x
    exact ((hasDerivAt_E' c x).mul (hf x)).add ((hasDerivAt_E c x).mul (hf' x))
  rw [schr_eq h d1 d2, slOp_eq h hf hf']
  unfold liouvilleMap
  simp only [c]; ring

lemma part2b (h : ℝ) (f : ℝ → ℝ) :
    (∫ x in (-Real.pi)..Real.pi, (liouvilleMap h f x) ^ 2) =
      ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x := by
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  simp only [liouvilleMap, slWeight]
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf

lemma part3 (h : ℝ) (g g' g'' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x) (y : ℝ) :
    4 * schrodingerOp h g (2 * y) - (h ^ 2 / 2) * g (2 * y) =
      whittakerHillOp h (fun t => g (2 * t)) y := by
  have d1 : ∀ t, HasDerivAt (fun t => g (2 * t)) (g' (2 * t) * 2) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2:ℝ)
    exact (hg (2 * t)).comp t hl
  have d2 : ∀ t, HasDerivAt (fun t => g' (2 * t) * 2) (g'' (2 * t) * 2 * 2) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2:ℝ)
    exact ((hg' (2 * t)).comp t hl).mul_const 2
  unfold whittakerHillOp
  rw [deriv_eq d1, deriv_eq d2, schr_eq h hg hg']
  have hc : Real.cos (4 * y) = 1 - 2 * Real.sin (2 * y) ^ 2 := by
    rw [show 4 * y = 2 * (2 * y) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (2 * y)]
  rw [hc]; ring

lemma part4 (h : ℝ) :
    (∀ x, slOp h (fun _ => 1) x = 0) ∧
       (∀ x, schrodingerOp h (fun t => Real.exp ((h / 2) * Real.cos t)) x = 0) ∧
       (∀ y, whittakerHillOp h (fun t => Real.exp ((h / 2) * Real.cos (2 * t))) y =
         -(h ^ 2 / 2) * Real.exp ((h / 2) * Real.cos (2 * y))) := by
  have hs : ∀ x, slOp h (fun _ => 1) x = 0 := by
    intro x
    rw [slOp_eq h (f' := fun _ => 0) (f'' := fun _ => 0) (fun x => hasDerivAt_const x 1)
      (fun x => hasDerivAt_const x 0)]
    ring
  have hE : ∀ x, schrodingerOp h (fun t => Real.exp ((h / 2) * Real.cos t)) x = 0 := by
    intro x
    have := part2a h (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun x => hasDerivAt_const x 1)
      (fun x => hasDerivAt_const x 0) x
    rw [hs, mul_zero] at this
    have e : liouvilleMap h (fun _ => 1) = fun t => Real.exp ((h / 2) * Real.cos t) := by
      funext t; simp [liouvilleMap]
    rwa [e] at this
  refine ⟨hs, hE, fun y => ?_⟩
  have := part3 h (fun t => Real.exp ((h / 2) * Real.cos t))
    (fun x => Real.exp ((h / 2) * Real.cos x) * (-((h / 2) * Real.sin x)))
    (fun x => Real.exp ((h / 2) * Real.cos x) * ((h / 2) ^ 2 * Real.sin x ^ 2 -
      (h / 2) * Real.cos x))
    (hasDerivAt_E (h / 2)) (hasDerivAt_E' (h / 2)) y
  rw [← this, hE]; ring

/-- Cauchy–Schwarz on an interval. -/
lemma cs (φ : ℝ → ℝ) (hφ : Continuous φ) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, φ x) ^ 2 ≤ (b - a) * ∫ x in a..b, φ x ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set I := ∫ x in a..b, φ x
  set J := ∫ x in a..b, φ x ^ 2
  set L := b - a
  have hL : 0 < L := by simp only [L]; linarith
  set c := I / L
  have h0 : 0 ≤ ∫ x in a..b, (c - φ x) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have e : ∫ x in a..b, (c - φ x) ^ 2 = c ^ 2 * L - 2 * c * I + J := by
    have : (fun x => (c - φ x) ^ 2) = fun x => (c ^ 2 - 2 * c * φ x) + φ x ^ 2 := by
      funext x; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    · simp only [smul_eq_mul, I, J, L]; ring
    all_goals first
      | exact intervalIntegrable_const
      | (apply Continuous.intervalIntegrable; fun_prop)
  rw [e] at h0
  have : c ^ 2 * L - 2 * c * I + J = J - I ^ 2 / L := by
    simp only [c]; field_simp; ring
  rw [this] at h0
  have := (div_le_iff₀ hL).1 (by linarith : I ^ 2 / L ≤ J)
  linarith

lemma abs_int : ∫ x in (-Real.pi)..Real.pi, |x| = Real.pi ^ 2 := by
  have hp := Real.pi_pos
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have e1 : ∫ x in (-Real.pi)..0, |x| = ∫ x in (-Real.pi)..0, -x := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact abs_of_nonpos hx.2
  have e2 : ∫ x in (0:ℝ)..Real.pi, |x| = ∫ x in (0:ℝ)..Real.pi, x := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact abs_of_nonneg hx.1
  rw [e1, e2, intervalIntegral.integral_neg, integral_id, integral_id]
  ring

lemma pointwise (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (x : ℝ) (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    (f x - f 0) ^ 2 ≤ |x| * ∫ t in (-Real.pi)..Real.pi, f' t ^ 2 := by
  have hp := Real.pi_pos
  have hint : ∀ a b : ℝ, ∫ t in a..b, f' t = f b - f a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hc.intervalIntegrable _ _)
  have hsq : Continuous fun t => f' t ^ 2 := by fun_prop
  rcases le_total 0 x with h0 | h0
  · have h1 := cs f' hc 0 x h0
    rw [hint] at h1
    have h2 : ∫ t in (0:ℝ)..x, f' t ^ 2 ≤ ∫ t in (-Real.pi)..Real.pi, f' t ^ 2 :=
      intervalIntegral.integral_mono_interval (by linarith) h0 hx.2
        (Filter.Eventually.of_forall (fun t => sq_nonneg _)) (hsq.intervalIntegrable _ _)
    rw [abs_of_nonneg h0]
    calc (f x - f 0) ^ 2 ≤ (x - 0) * ∫ t in (0:ℝ)..x, f' t ^ 2 := h1
      _ ≤ x * ∫ t in (-Real.pi)..Real.pi, f' t ^ 2 := by
        rw [sub_zero]; exact mul_le_mul_of_nonneg_left h2 h0
  · have h1 := cs f' hc x 0 h0
    rw [hint] at h1
    have h2 : ∫ t in x..0, f' t ^ 2 ≤ ∫ t in (-Real.pi)..Real.pi, f' t ^ 2 :=
      intervalIntegral.integral_mono_interval hx.1 h0 (by linarith)
        (Filter.Eventually.of_forall (fun t => sq_nonneg _)) (hsq.intervalIntegrable _ _)
    rw [abs_of_nonpos h0]
    calc (f x - f 0) ^ 2 = (f 0 - f x) ^ 2 := by ring
      _ ≤ (0 - x) * ∫ t in x..0, f' t ^ 2 := h1
      _ ≤ -x * ∫ t in (-Real.pi)..Real.pi, f' t ^ 2 := by
        rw [zero_sub]; exact mul_le_mul_of_nonneg_left h2 (by linarith)

lemma w_bounds (h x : ℝ) (hh : 0 ≤ h) :
    slWeight h x ≤ Real.exp h ∧ Real.exp (-h) ≤ slWeight h x := by
  unfold slWeight
  constructor
  · apply Real.exp_le_exp.2; nlinarith [Real.cos_le_one x]
  · apply Real.exp_le_exp.2; nlinarith [Real.neg_one_le_cos x]

lemma poincare (h : ℝ) (hh : 0 ≤ h) (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (horth : (∫ x in (-Real.pi)..Real.pi, f x * slWeight h x) = 0) :
    (Real.exp (-2 * h) / Real.pi ^ 2) *
        (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x) ≤
      ∫ x in (-Real.pi)..Real.pi, f' x * f' x * slWeight h x := by
  have hp := Real.pi_pos
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hcw : Continuous (slWeight h) := by unfold slWeight; fun_prop
  have hle : -Real.pi ≤ Real.pi := by linarith
  set c := f 0
  set K := ∫ t in (-Real.pi)..Real.pi, f' t ^ 2
  set Z := ∫ x in (-Real.pi)..Real.pi, slWeight h x
  have hZ : 0 ≤ Z := intervalIntegral.integral_nonneg hle
    (fun x _ => (Real.exp_pos _).le)
  -- step 1
  have s1 : (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x) ≤
      ∫ x in (-Real.pi)..Real.pi, (f x - c) ^ 2 * slWeight h x := by
    have e : (fun x => (f x - c) ^ 2 * slWeight h x) =
        fun x => ((f x) ^ 2 * slWeight h x - (2 * c) * (f x * slWeight h x)) +
          c ^ 2 * slWeight h x := by funext x; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, horth]
    · nlinarith [mul_nonneg (sq_nonneg c) hZ]
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  -- step 2
  have s2 : (∫ x in (-Real.pi)..Real.pi, (f x - c) ^ 2 * slWeight h x) ≤
      Real.exp h * ∫ x in (-Real.pi)..Real.pi, (f x - c) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hle
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro x _
      have := (w_bounds h x hh).1
      nlinarith [sq_nonneg (f x - c)]
  -- step 3
  have s3 : (∫ x in (-Real.pi)..Real.pi, (f x - c) ^ 2) ≤ Real.pi ^ 2 * K := by
    calc (∫ x in (-Real.pi)..Real.pi, (f x - c) ^ 2)
        ≤ ∫ x in (-Real.pi)..Real.pi, |x| * K := by
          apply intervalIntegral.integral_mono_on hle
          · apply Continuous.intervalIntegrable; fun_prop
          · apply Continuous.intervalIntegrable; fun_prop
          · intro x hx; exact pointwise f f' hf hc x hx
      _ = Real.pi ^ 2 * K := by rw [intervalIntegral.integral_mul_const, abs_int]
  -- step 4
  have s4 : K ≤ Real.exp h * ∫ x in (-Real.pi)..Real.pi, f' x * f' x * slWeight h x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hle
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro x _
      have h1 := (w_bounds h x hh).2
      have h2 : 1 ≤ Real.exp h * slWeight h x := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos h).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      nlinarith [sq_nonneg (f' x)]
  have hK : 0 ≤ K := intervalIntegral.integral_nonneg hle (fun x _ => sq_nonneg _)
  set Q := ∫ x in (-Real.pi)..Real.pi, f' x * f' x * slWeight h x
  set P := ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x
  have hE : Real.exp (-2 * h) * (Real.exp h * Real.exp h) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp; ring_nf
  have hP : P ≤ Real.exp h * (Real.pi ^ 2 * (Real.exp h * Q)) := by
    have := mul_le_mul_of_nonneg_left s4 (by positivity : (0:ℝ) ≤ Real.exp h * Real.pi ^ 2)
    nlinarith [Real.exp_pos h]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hP (Real.exp_pos (-2 * h)).le
  calc Real.exp (-2 * h) * P ≤ Real.exp (-2 * h) * (Real.exp h * (Real.pi ^ 2 * (Real.exp h * Q))) :=
        this
    _ = (Real.exp (-2 * h) * (Real.exp h * Real.exp h)) * (Q * Real.pi ^ 2) := by ring
    _ = Q * Real.pi ^ 2 := by rw [hE, one_mul]

lemma part6 (h : ℝ) :
    0 < (∫ x in (-Real.pi)..Real.pi, slWeight h x) ∧
       (∫ x in (-Real.pi)..Real.pi, Real.cos x * slWeight h x) =
         h * (∫ x in (-Real.pi)..Real.pi, (Real.sin x) ^ 2 * slWeight h x) := by
  have hp := Real.pi_pos
  have hcw : Continuous (slWeight h) := by unfold slWeight; fun_prop
  refine ⟨intervalIntegral.intervalIntegral_pos_of_pos_on (hcw.intervalIntegrable _ _)
    (fun x _ => Real.exp_pos _) (by linarith), ?_⟩
  have hF : ∀ x, HasDerivAt (fun t => Real.sin t * slWeight h t)
      (Real.cos x * slWeight h x + Real.sin x * (-(h * Real.sin x) * slWeight h x)) x :=
    fun x => (hasDerivAt_sin x).mul (hasDerivAt_w h x)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
    (fun x _ => hF x) (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [Real.sin_neg, Real.sin_pi, neg_zero, zero_mul, sub_zero] at this
  have e : (fun x => Real.cos x * slWeight h x + Real.sin x * (-(h * Real.sin x) * slWeight h x))
      = fun x => Real.cos x * slWeight h x - h * ((Real.sin x) ^ 2 * slWeight h x) := by
    funext x; ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul] at this
  · linarith
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

end OMA.P324278

open OMA.P324278 OMA.S_mo_324278 in
/-- Integration by parts, explicit derivative computations, and a Cauchy–Schwarz based
weighted Poincaré inequality with constant `π² e^{2h}`. -/
theorem OMA.solution : type_of% @OMA.S_mo_324278.main := by
  intro h
  refine ⟨fun f f' f'' g g' hf hf' hg hc hcg h1 h2 => part1 h f f' f'' g g' hf hf' hg hc hcg h1 h2,
    fun f f' f'' hf hf' => ⟨fun x => part2a h f f' f'' hf hf' x, fun _ => part2b h f⟩,
    fun g g' g'' hg hg' y => part3 h g g' g'' hg hg' y, part4 h, fun hh => ?_, part6 h⟩
  refine ⟨by positivity, fun f f' f'' hf hf' hc h1 h2 horth => ?_⟩
  have hcf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have key : (∫ x in (-Real.pi)..Real.pi, slOp h f x * f x * slWeight h x) =
      ∫ x in (-Real.pi)..Real.pi, f' x * f' x * slWeight h x :=
    part1 h f f' f'' f f' hf hf' hf hc hcf' h1 h2
  have hpo := poincare h hh f f' hf hcf' horth
  refine ⟨by rw [key]; exact hpo, fun lam hlam hpos => ?_⟩
  have e : (∫ x in (-Real.pi)..Real.pi, slOp h f x * f x * slWeight h x) =
      lam * ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp only [hlam]; ring
  rw [← key, e] at hpo
  exact le_of_mul_le_mul_right hpo hpos
