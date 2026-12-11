import OMAStatements.S_mo_324278

/-!
# Proof of Sturm–Liouville Operator, Whittaker–Hill Equivalence & Spectral Gap (MO 324278)

Complete formal proof of the main theorem:
1. Integration by parts for `L_h f = -f'' + h sin(x) f'` on `[-π, π]` with
   weight `w_h(x) = exp(h cos x)` and Neumann boundary conditions.
2. Exact Liouville intertwining with the Schrödinger operator `H_h`, `L^2`
   isometry, and rescaling `y = x/2` to the Whittaker–Hill operator `4 H_h - h^2/2`.
3. Exact ground-state eigenfunctions for `L_h`, `H_h`, and `whittakerHillOp h`.
4. Elementary Cauchy–Schwarz + Poincaré–Holley–Stroock spectral gap lower bound
   `λ ≥ exp(-2h) / π^2 > 0`.
5. Positivity of the partition function and the Bessel moment identity via FTC.
-/

namespace OMA.P_mo_324278

open OMA.S_mo_324278

-- ============================================================================
-- Section 1: Basic Derivative & Continuity Lemmas
-- ============================================================================

private theorem continuous_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt

private theorem deriv_fun_eq {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) : deriv f = f' :=
  funext fun x => (hf x).deriv

private theorem slOp_eq {h : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) :
    slOp h f x = -f'' x + h * Real.sin x * f' x := by
  simp only [slOp, deriv_fun_eq hf, deriv_fun_eq hf']

private theorem continuous_slWeight (h : ℝ) : Continuous (slWeight h) :=
  Real.continuous_exp.comp (Real.continuous_cos.const_mul h)

private theorem hasDerivAt_slWeight (h x : ℝ) :
    HasDerivAt (slWeight h) (-h * Real.sin x * slWeight h x) x := by
  have h1 : HasDerivAt (fun t => h * Real.cos t) (h * -Real.sin x) x :=
    (Real.hasDerivAt_cos x).const_mul h
  exact h1.exp.congr_deriv (by simp only [slWeight]; ring)

private theorem hasDerivAt_exp_half (h x : ℝ) :
    HasDerivAt (fun t => Real.exp ((h / 2) * Real.cos t))
      (-(h / 2) * Real.sin x * Real.exp ((h / 2) * Real.cos x)) x := by
  have h1 : HasDerivAt (fun t => (h / 2) * Real.cos t) ((h / 2) * -Real.sin x) x :=
    (Real.hasDerivAt_cos x).const_mul (h / 2)
  exact h1.exp.congr_deriv (by ring)

-- ============================================================================
-- Section 2: Part 1 — Self-Adjointness & Dirichlet Energy (IBP)
-- ============================================================================

private theorem sl_ibp (h : ℝ) (f f' f'' g g' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hf'' : Continuous f'') (hg' : Continuous g')
    (hbc1 : f' (-Real.pi) = 0) (hbc2 : f' Real.pi = 0) :
    (∫ x in (-Real.pi)..Real.pi, slOp h f x * g x * slWeight h x) =
      ∫ x in (-Real.pi)..Real.pi, f' x * g' x * slWeight h x := by
  have hcf' : Continuous f' := continuous_of_hasDerivAt hf'
  have hcg : Continuous g := continuous_of_hasDerivAt hg
  have hcw : Continuous (slWeight h) := continuous_slWeight h
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => f' t * g t * slWeight h t)
        (f' x * g' x * slWeight h x - slOp h f x * g x * slWeight h x) x := by
    intro x _
    have h1 := ((hf' x).mul (hg x)).mul (hasDerivAt_slWeight h x)
    exact h1.congr_deriv (by simp only [Pi.mul_apply]; rw [slOp_eq hf hf' x]; ring)
  have hcont_sl : Continuous (fun x => slOp h f x * g x * slWeight h x) := by
    have heq : (fun x => slOp h f x * g x * slWeight h x) =
        fun x => (-f'' x + h * Real.sin x * f' x) * g x * slWeight h x := by
      funext x; rw [slOp_eq hf hf' x]
    rw [heq]
    exact ((hf''.neg.add ((Real.continuous_sin.const_mul h).mul hcf')).mul hcg).mul hcw
  have hcont_dir : Continuous (fun x => f' x * g' x * slWeight h x) :=
    (hcf'.mul hg').mul hcw
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont_dir.sub hcont_sl).intervalIntegrable _ _)
  rw [hbc2, hbc1] at hftc
  simp only [zero_mul, sub_self] at hftc
  rw [intervalIntegral.integral_sub (hcont_dir.intervalIntegrable _ _)
    (hcont_sl.intervalIntegrable _ _)] at hftc
  linarith

-- ============================================================================
-- Section 3: Part 2 — Liouville Transformation & Whittaker–Hill Rescaling
-- ============================================================================

private theorem liouville_intertwine (h : ℝ) (f f' f'' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) :
    schrodingerOp h (liouvilleMap h f) x =
      Real.exp ((h / 2) * Real.cos x) * slOp h f x := by
  let g1 : ℝ → ℝ := fun t =>
    Real.exp ((h / 2) * Real.cos t) * (f' t - (h / 2) * Real.sin t * f t)
  have hg1 : ∀ t, HasDerivAt (liouvilleMap h f) (g1 t) t := by
    intro t
    have hd := (hasDerivAt_exp_half h t).mul (hf t)
    exact hd.congr_deriv (by simp only [g1]; ring)
  let g2 : ℝ → ℝ := fun t =>
    Real.exp ((h / 2) * Real.cos t) *
      (f'' t - h * Real.sin t * f' t +
        (h / 4) * (h * (Real.sin t) ^ 2 - 2 * Real.cos t) * f t)
  have hg2 : ∀ t, HasDerivAt g1 (g2 t) t := by
    intro t
    have hinner : HasDerivAt (fun s => f' s - (h / 2) * Real.sin s * f s)
        (f'' t - ((h / 2) * Real.cos t * f t + (h / 2) * Real.sin t * f' t)) t := by
      have hsin := ((Real.hasDerivAt_sin t).const_mul (h / 2)).mul (hf t)
      exact (hf' t).sub hsin
    have hd := (hasDerivAt_exp_half h t).mul hinner
    exact hd.congr_deriv (by simp only [g2]; ring)
  simp only [schrodingerOp, liouvilleMap, deriv_fun_eq hg1, deriv_fun_eq hg2, slOp_eq hf hf' x, g2]
  ring

private theorem liouville_isometry (h : ℝ) (f : ℝ → ℝ) :
    (∫ x in (-Real.pi)..Real.pi, (liouvilleMap h f x) ^ 2) =
      ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x := by
  congr 1
  funext x
  simp only [liouvilleMap, slWeight]
  have hexp : Real.exp ((h / 2) * Real.cos x) ^ 2 = Real.exp (h * Real.cos x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc (Real.exp ((h / 2) * Real.cos x) * f x) ^ 2
      = Real.exp ((h / 2) * Real.cos x) ^ 2 * (f x) ^ 2 := by ring
    _ = (f x) ^ 2 * Real.exp (h * Real.cos x) := by rw [hexp]; ring

private theorem whittakerHill_rescale (h : ℝ) (g g' g'' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x) (y : ℝ) :
    4 * schrodingerOp h g (2 * y) - (h ^ 2 / 2) * g (2 * y) =
      whittakerHillOp h (fun t => g (2 * t)) y := by
  have hu1 : ∀ t, HasDerivAt (fun s => g (2 * s)) (2 * g' (2 * t)) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact ((hg (2 * t)).comp t hmul).congr_deriv (by ring)
  have hu2 : ∀ t, HasDerivAt (fun s => 2 * g' (2 * s)) (4 * g'' (2 * t)) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact (((hg' (2 * t)).comp t hmul).const_mul 2).congr_deriv (by ring)
  simp only [schrodingerOp, whittakerHillOp, deriv_fun_eq hg, deriv_fun_eq hg',
    deriv_fun_eq hu1, deriv_fun_eq hu2]
  have hcos4 : Real.cos (4 * y) = 2 * (Real.cos (2 * y)) ^ 2 - 1 := by
    rw [show (4 : ℝ) * y = 2 * (2 * y) by ring, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (2 * y)
  linear_combination (h ^ 2 / 2 * g (2 * y)) * hcos4 + (h ^ 2 * g (2 * y)) * hsc

-- ============================================================================
-- Section 4: Part 3 — Exact Ground State
-- ============================================================================

private theorem slOp_const_one (h x : ℝ) : slOp h (fun _ => 1) x = 0 := by
  have h1 : ∀ t, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := fun t => hasDerivAt_const t 1
  have h2 : ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := fun t => hasDerivAt_const t 0
  rw [slOp_eq h1 h2 x]
  ring

private theorem schrodingerOp_ground (h x : ℝ) :
    schrodingerOp h (fun t => Real.exp ((h / 2) * Real.cos t)) x = 0 := by
  have h1 : ∀ t, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := fun t => hasDerivAt_const t 1
  have h2 : ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := fun t => hasDerivAt_const t 0
  have heq : (fun t => Real.exp ((h / 2) * Real.cos t)) = liouvilleMap h (fun _ => 1) := by
    funext t; simp [liouvilleMap]
  rw [heq, liouville_intertwine h (fun _ => 1) (fun _ => 0) (fun _ => 0) h1 h2 x,
    slOp_const_one h x, mul_zero]

private theorem whittakerHillOp_ground (h y : ℝ) :
    whittakerHillOp h (fun t => Real.exp ((h / 2) * Real.cos (2 * t))) y =
      -(h ^ 2 / 2) * Real.exp ((h / 2) * Real.cos (2 * y)) := by
  let g : ℝ → ℝ := fun t => Real.exp ((h / 2) * Real.cos t)
  let g' : ℝ → ℝ := fun t => -(h / 2) * Real.sin t * Real.exp ((h / 2) * Real.cos t)
  let g'' : ℝ → ℝ := fun t =>
    (-(h / 2) * Real.cos t + (h / 2) ^ 2 * (Real.sin t) ^ 2) * Real.exp ((h / 2) * Real.cos t)
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t => hasDerivAt_exp_half h t
  have hg' : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 := ((Real.hasDerivAt_sin t).const_mul (-(h / 2))).mul (hasDerivAt_exp_half h t)
    exact h1.congr_deriv (by simp only [g'']; ring)
  have hres := whittakerHill_rescale h g g' g'' hg hg' y
  rw [← hres, schrodingerOp_ground h (2 * y)]
  ring

-- ============================================================================
-- Section 5: Part 4 — Elementary Poincaré–Holley–Stroock Spectral Gap
-- ============================================================================

private theorem cauchy_schwarz_ftc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hcf' : Continuous f') :
    (f b - f a) ^ 2 ≤ (b - a) * ∫ t in a..b, (f' t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hnn : 0 ≤ ∫ t in a..b, ((b - a) * f' t - (f b - f a)) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
    have hexp : (fun t => ((b - a) * f' t - (f b - f a)) ^ 2) =
        fun t => (b - a) ^ 2 * (f' t) ^ 2 - 2 * (b - a) * (f b - f a) * f' t +
          (f b - f a) ^ 2 := by
      funext t; ring
    rw [hexp] at hnn
    have hi1 : IntervalIntegrable (fun t => (b - a) ^ 2 * (f' t) ^ 2) MeasureTheory.volume a b :=
      ((hcf'.pow 2).const_mul _).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun t => 2 * (b - a) * (f b - f a) * f' t) MeasureTheory.volume a b :=
      (hcf'.const_mul _).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun _ : ℝ => (f b - f a) ^ 2) MeasureTheory.volume a b :=
      continuous_const.intervalIntegrable a b
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hcf'.intervalIntegrable a b)] at hnn
    simp only [smul_eq_mul] at hnn
    nlinarith

private theorem sq_sub_zero_le_abs_mul_energy {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hcf' : Continuous f')
    {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    (f x - f 0) ^ 2 ≤ |x| * ∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 := by
  have hi : ∀ u v, IntervalIntegrable (fun t => (f' t) ^ 2) MeasureTheory.volume u v :=
    fun u v => (hcf'.pow 2).intervalIntegrable u v
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    have hcs := cauchy_schwarz_ftc hx0 hf hcf'
    rw [sub_zero] at hcs
    have hle1 : ∫ t in (0 : ℝ)..x, (f' t) ^ 2 ≤ ∫ t in (0 : ℝ)..Real.pi, (f' t) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x Real.pi)]
      have hnn : 0 ≤ ∫ t in x..Real.pi, (f' t) ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 (fun t _ => sq_nonneg (f' t))
      linarith
    have hle2 : ∫ t in (0 : ℝ)..Real.pi, (f' t) ^ 2 ≤ ∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) 0) (hi 0 Real.pi)]
      have hnn : 0 ≤ ∫ t in (-Real.pi)..(0 : ℝ), (f' t) ^ 2 :=
        intervalIntegral.integral_nonneg (neg_nonpos.mpr hpi) (fun t _ => sq_nonneg (f' t))
      linarith
    exact le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hle1 hle2) hx0)
  · rw [abs_of_nonpos hx0]
    have hcs := cauchy_schwarz_ftc hx0 hf hcf'
    have hsq : (f x - f 0) ^ 2 = (f 0 - f x) ^ 2 := by ring
    rw [hsq]
    rw [zero_sub] at hcs
    have hle1 : ∫ t in x..(0 : ℝ), (f' t) ^ 2 ≤ ∫ t in (-Real.pi)..(0 : ℝ), (f' t) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) x) (hi x 0)]
      have hnn : 0 ≤ ∫ t in (-Real.pi)..x, (f' t) ^ 2 :=
        intervalIntegral.integral_nonneg hx.1 (fun t _ => sq_nonneg (f' t))
      linarith
    have hle2 : ∫ t in (-Real.pi)..(0 : ℝ), (f' t) ^ 2 ≤ ∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) 0) (hi 0 Real.pi)]
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, (f' t) ^ 2 :=
        intervalIntegral.integral_nonneg hpi (fun t _ => sq_nonneg (f' t))
      linarith
    exact le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hle1 hle2) (neg_nonneg.mpr hx0))

private theorem integral_abs_Icc_pi :
    (∫ x in (-Real.pi)..Real.pi, |x|) = Real.pi ^ 2 := by
  have hi1 : IntervalIntegrable (fun x : ℝ => |x|) MeasureTheory.volume (-Real.pi) 0 :=
    continuous_abs.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ => |x|) MeasureTheory.volume 0 Real.pi :=
    continuous_abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hleft : (∫ x in (-Real.pi)..(0 : ℝ), |x|) = Real.pi ^ 2 / 2 := by
    have hcongr : (∫ x in (-Real.pi)..(0 : ℝ), |x|) = ∫ x in (-Real.pi)..(0 : ℝ), -x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (neg_nonpos.mpr hpi)] at hx
      exact abs_of_nonpos hx.2
    rw [hcongr]
    have hd : ∀ x ∈ Set.uIcc (-Real.pi) 0, HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
      intro x _
      exact (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_neg.intervalIntegrable _ _)]
    ring
  have hright : (∫ x in (0 : ℝ)..Real.pi, |x|) = Real.pi ^ 2 / 2 := by
    have hcongr : (∫ x in (0 : ℝ)..Real.pi, |x|) = ∫ x in (0 : ℝ)..Real.pi, x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hpi] at hx
      exact abs_of_nonneg hx.1
    rw [hcongr]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      intro x _
      exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
    ring
  rw [hleft, hright]
  ring

private theorem spectral_gap_ineq {h : ℝ} (hh : 0 ≤ h) (f f' f'' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'')
    (hbc1 : f' (-Real.pi) = 0) (hbc2 : f' Real.pi = 0)
    (horth : (∫ x in (-Real.pi)..Real.pi, f x * slWeight h x) = 0) :
    (Real.exp (-2 * h) / Real.pi ^ 2) *
      (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x) ≤
      ∫ x in (-Real.pi)..Real.pi, slOp h f x * f x * slWeight h x := by
  have hcf : Continuous f := continuous_of_hasDerivAt hf
  have hcf' : Continuous f' := continuous_of_hasDerivAt hf'
  have hcw : Continuous (slWeight h) := continuous_slWeight h
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  -- Step 1: Variance minimization at f 0
  have hvar : (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x) ≤
      ∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2 * slWeight h x := by
    have hexp : (fun x => (f x - f 0) ^ 2 * slWeight h x) =
        fun x => (f x) ^ 2 * slWeight h x - (2 * f 0) * (f x * slWeight h x) +
          (f 0) ^ 2 * slWeight h x := by
      funext x; ring
    rw [hexp]
    have hi1 : IntervalIntegrable (fun x => (f x) ^ 2 * slWeight h x) MeasureTheory.volume (-Real.pi) Real.pi :=
      ((hcf.pow 2).mul hcw).intervalIntegrable (-Real.pi) Real.pi
    have hi2 : IntervalIntegrable (fun x => (2 * f 0) * (f x * slWeight h x)) MeasureTheory.volume (-Real.pi) Real.pi :=
      ((hcf.mul hcw).const_mul (2 * f 0)).intervalIntegrable (-Real.pi) Real.pi
    have hi3 : IntervalIntegrable (fun x => (f 0) ^ 2 * slWeight h x) MeasureTheory.volume (-Real.pi) Real.pi :=
      (hcw.const_mul ((f 0) ^ 2)).intervalIntegrable (-Real.pi) Real.pi
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, horth, mul_zero, sub_zero]
    have hwnn : 0 ≤ ∫ x in (-Real.pi)..Real.pi, slWeight h x :=
      intervalIntegral.integral_nonneg hle_pi (fun x _ => le_of_lt (Real.exp_pos _))
    nlinarith [sq_nonneg (f 0)]
  -- Step 2: Upper weight bound slWeight h x ≤ exp h
  have hw_le : ∀ x, slWeight h x ≤ Real.exp h := fun x =>
    Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one x])
  have hw_ge : ∀ x, Real.exp (-h) ≤ slWeight h x := fun x =>
    Real.exp_le_exp.mpr (by nlinarith [Real.neg_one_le_cos x])
  have hstep2 : (∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2 * slWeight h x) ≤
      Real.exp h * ∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hle_pi
      (((hcf.sub continuous_const).pow 2).mul hcw |>.intervalIntegrable _ _)
      (((hcf.sub continuous_const).pow 2).const_mul _ |>.intervalIntegrable _ _)
    intro x _
    calc (f x - f 0) ^ 2 * slWeight h x
        ≤ (f x - f 0) ^ 2 * Real.exp h := mul_le_mul_of_nonneg_left (hw_le x) (sq_nonneg _)
      _ = Real.exp h * (f x - f 0) ^ 2 := mul_comm _ _
  -- Step 3: Poincaré bound ∫ (f x - f 0)^2 ≤ π^2 * ∫ (f' t)^2
  have hstep3 : (∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2) ≤
      Real.pi ^ 2 * ∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 := by
    rw [← integral_abs_Icc_pi, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hle_pi
      (((hcf.sub continuous_const).pow 2).intervalIntegrable _ _)
      ((continuous_abs.mul continuous_const).intervalIntegrable _ _)
    intro x hx
    exact sq_sub_zero_le_abs_mul_energy hf hcf' hx
  -- Step 4: Lower weight bound ∫ (f')^2 ≤ exp h * ∫ (f')^2 * w_h
  have hstep4 : (∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2) ≤
      Real.exp h * ∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 * slWeight h t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hle_pi
      ((hcf'.pow 2).intervalIntegrable _ _)
      (((hcf'.pow 2).mul hcw).const_mul _ |>.intervalIntegrable _ _)
    intro t _
    have h1 : (1 : ℝ) ≤ Real.exp h * slWeight h t := by
      have hmul := mul_le_mul_of_nonneg_left (hw_ge t) (le_of_lt (Real.exp_pos h))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      exact hmul
    calc (f' t) ^ 2 = (f' t) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (f' t) ^ 2 * (Real.exp h * slWeight h t) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = Real.exp h * ((f' t) ^ 2 * slWeight h t) := by ring
  -- Combine Steps 1–4 and apply IBP
  have hibp := sl_ibp h f f' f'' f f' hf hf' hf hf'' hcf' hbc1 hbc2
  have hcomb : (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x) ≤
      Real.exp (2 * h) * Real.pi ^ 2 *
        ∫ t in (-Real.pi)..Real.pi, slOp h f t * f t * slWeight h t := by
    have hdir : (∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 * slWeight h t) =
        ∫ t in (-Real.pi)..Real.pi, slOp h f t * f t * slWeight h t := by
      rw [hibp]
      congr 1; funext t; ring
    rw [← hdir]
    have h23 : (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x) ≤
        (Real.exp h * Real.pi ^ 2) * ∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 := by
      have htmp := le_trans hvar (le_trans hstep2
        (mul_le_mul_of_nonneg_left hstep3 (le_of_lt (Real.exp_pos h))))
      linarith
    have h234 : (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x) ≤
        (Real.exp h * Real.pi ^ 2) *
          (Real.exp h * ∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 * slWeight h t) :=
      le_trans h23 (mul_le_mul_of_nonneg_left hstep4 (by positivity))
    have hexp2 : Real.exp h * Real.exp h = Real.exp (2 * h) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrew : (Real.exp h * Real.pi ^ 2) *
        (Real.exp h * ∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 * slWeight h t) =
        Real.exp (2 * h) * Real.pi ^ 2 *
          ∫ t in (-Real.pi)..Real.pi, (f' t) ^ 2 * slWeight h t := by
      rw [← hexp2]; ring
    rwa [hrew] at h234
  have hcpos : 0 < Real.exp (-2 * h) / Real.pi ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hcpos)
  have hcancel : (Real.exp (-2 * h) / Real.pi ^ 2) * (Real.exp (2 * h) * Real.pi ^ 2) = 1 := by
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt Real.pi_pos)
    have hexp : Real.exp (-2 * h) * Real.exp (2 * h) = 1 := by
      rw [← Real.exp_add]; simp
    calc (Real.exp (-2 * h) / Real.pi ^ 2) * (Real.exp (2 * h) * Real.pi ^ 2)
        = (Real.exp (-2 * h) * Real.exp (2 * h)) * (Real.pi ^ 2 / Real.pi ^ 2) := by ring
      _ = 1 * 1 := by rw [hexp, div_self hpi2]
      _ = 1 := one_mul 1
  calc (Real.exp (-2 * h) / Real.pi ^ 2) *
        (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x)
      ≤ (Real.exp (-2 * h) / Real.pi ^ 2) *
        (Real.exp (2 * h) * Real.pi ^ 2 *
          ∫ t in (-Real.pi)..Real.pi, slOp h f t * f t * slWeight h t) := hmul
    _ = ((Real.exp (-2 * h) / Real.pi ^ 2) * (Real.exp (2 * h) * Real.pi ^ 2)) *
        ∫ t in (-Real.pi)..Real.pi, slOp h f t * f t * slWeight h t := by ring
    _ = ∫ t in (-Real.pi)..Real.pi, slOp h f t * f t * slWeight h t := by rw [hcancel, one_mul]

-- ============================================================================
-- Section 6: Part 5 — Partition Function Positivity & Bessel Moment Identity
-- ============================================================================

private theorem partition_pos (h : ℝ) :
    0 < ∫ x in (-Real.pi)..Real.pi, slWeight h x := by
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hbound : (∫ _ in (-Real.pi)..Real.pi, Real.exp (-|h|)) ≤
      ∫ x in (-Real.pi)..Real.pi, slWeight h x := by
    apply intervalIntegral.integral_mono_on hle_pi
      (continuous_const.intervalIntegrable _ _)
      ((continuous_slWeight h).intervalIntegrable _ _)
    intro x _
    apply Real.exp_le_exp.mpr
    have habs : |h * Real.cos x| ≤ |h| := by
      rw [abs_mul]
      calc |h| * |Real.cos x| ≤ |h| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg h)
        _ = |h| := mul_one _
    linarith [(abs_le.mp habs).1]
  rw [intervalIntegral.integral_const] at hbound
  simp only [smul_eq_mul] at hbound
  have hpos : 0 < (Real.pi - -Real.pi) * Real.exp (-|h|) := by
    have : 0 < Real.pi - -Real.pi := by linarith [Real.pi_pos]
    positivity
  exact lt_of_lt_of_le hpos hbound

private theorem bessel_moment_id (h : ℝ) :
    (∫ x in (-Real.pi)..Real.pi, Real.cos x * slWeight h x) =
      h * ∫ x in (-Real.pi)..Real.pi, (Real.sin x) ^ 2 * slWeight h x := by
  have hcw : Continuous (slWeight h) := continuous_slWeight h
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => Real.sin t * slWeight h t)
        (Real.cos x * slWeight h x - h * ((Real.sin x) ^ 2 * slWeight h x)) x := by
    intro x _
    exact ((Real.hasDerivAt_sin x).mul (hasDerivAt_slWeight h x)).congr_deriv (by ring)
  have hc1 : Continuous (fun x => Real.cos x * slWeight h x) := Real.continuous_cos.mul hcw
  have hc2 : Continuous (fun x => h * ((Real.sin x) ^ 2 * slWeight h x)) :=
    ((Real.continuous_sin.pow 2).mul hcw).const_mul h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc1.sub hc2).intervalIntegrable _ _)
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, zero_mul, sub_self] at hftc
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  linarith

end OMA.P_mo_324278

-- ============================================================================
-- Section 7: Main Theorem
-- ============================================================================

open OMA.S_mo_324278 OMA.P_mo_324278 in
theorem OMA.solution : type_of% @OMA.S_mo_324278.main := by
  intro h
  refine ⟨sl_ibp h, ?_, whittakerHill_rescale h, ?_, ?_, partition_pos h, bessel_moment_id h⟩
  · intro f f' f'' hf hf'
    exact ⟨liouville_intertwine h f f' f'' hf hf', fun _ => liouville_isometry h f⟩
  · exact ⟨slOp_const_one h, schrodingerOp_ground h, whittakerHillOp_ground h⟩
  · intro hh
    refine ⟨by positivity, ?_⟩
    intro f f' f'' hf hf' hf'' hbc1 hbc2 horth
    have hineq := spectral_gap_ineq hh f f' f'' hf hf' hf'' hbc1 hbc2 horth
    refine ⟨hineq, ?_⟩
    intro lam heig hpos
    have hrhs : (∫ x in (-Real.pi)..Real.pi, slOp h f x * f x * slWeight h x) =
        lam * ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x := by
      have hfun : (fun x => slOp h f x * f x * slWeight h x) =
          fun x => lam * ((f x) ^ 2 * slWeight h x) := by
        funext x; rw [heig x]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [hrhs] at hineq
    exact le_of_mul_le_mul_right hineq hpos
