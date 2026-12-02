import OMAStatements.S_mo_239819
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
Strict decrease in MathOverflow question 239819.
The defining series establish a differential inequality for I1 / I0.
This yields pointwise strict decrease and a power bound for the integrable tail.
-/

namespace AutoResearch

open Filter Finset

noncomputable def besselTerm (j : ℕ) (x : ℝ) (r : ℕ) : ℝ :=
  (j.factorial : ℝ) * x ^ r / ((r.factorial : ℝ) * ((j + r).factorial : ℝ))

noncomputable def besselPhi (j : ℕ) (x : ℝ) : ℝ :=
  ∑' r : ℕ, besselTerm j x r

theorem besselTerm_nonneg (j r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ besselTerm j x r := by
  unfold besselTerm
  positivity

@[simp] theorem besselTerm_zero (j : ℕ) (x : ℝ) : besselTerm j x 0 = 1 := by
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  simp [besselTerm, hj]

theorem besselTerm_le_expTerm (j r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselTerm j x r ≤ (j.factorial : ℝ) * (x ^ r / (r.factorial : ℝ)) := by
  have hfac : (1 : ℝ) ≤ ((j + r).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (j + r)
  unfold besselTerm
  rw [div_mul_eq_div_div]
  have hnum : 0 ≤ (j.factorial : ℝ) * x ^ r / (r.factorial : ℝ) := by positivity
  calc
    (j.factorial : ℝ) * x ^ r / (r.factorial : ℝ) / ((j + r).factorial : ℝ) ≤
        (j.factorial : ℝ) * x ^ r / (r.factorial : ℝ) / 1 := by gcongr
    _ = (j.factorial : ℝ) * (x ^ r / (r.factorial : ℝ)) := by ring

theorem summable_besselTerm (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (besselTerm j x) := by
  exact Summable.of_nonneg_of_le (fun r => besselTerm_nonneg j r hx)
    (fun r => besselTerm_le_expTerm j r hx)
    ((Real.summable_pow_div_factorial x).mul_left (j.factorial : ℝ))

theorem besselPhi_ge_one (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ besselPhi j x := by
  have hs := summable_besselTerm j hx
  have h := hs.le_tsum 0 (fun r _ => besselTerm_nonneg j r hx)
  simpa [besselPhi] using h

theorem besselTerm_recurrence (j r : ℕ) (x : ℝ) :
    ((r + 1 : ℕ) : ℝ) * ((j + r + 1 : ℕ) : ℝ) * besselTerm j x (r + 1) =
      x * besselTerm j x r := by
  have hr : (r.factorial : ℝ) ≠ 0 := by positivity
  have hjr : ((j + r).factorial : ℝ) ≠ 0 := by positivity
  simp only [besselTerm, show j + (r + 1) = (j + r) + 1 by omega,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

theorem besselTerm_step_le (j r : ℕ) {x q : ℝ} (hx : 0 ≤ x)
    (hbound : x ≤ q * ((r + 1 : ℕ) : ℝ) * ((j + r + 1 : ℕ) : ℝ)) :
    besselTerm j x (r + 1) ≤ q * besselTerm j x r := by
  have hrec := besselTerm_recurrence j r x
  have hmul := mul_le_mul_of_nonneg_right hbound (besselTerm_nonneg j r hx)
  have hden : 0 < ((r + 1 : ℕ) : ℝ) * ((j + r + 1 : ℕ) : ℝ) := by positivity
  nlinarith

end AutoResearch

namespace AutoResearch.Mo239819

open Real Set Filter MeasureTheory
open scoped Topology

private noncomputable def a (k : ℕ) (u : ℝ) : ℝ := besselTerm 0 (u ^ 2 / 4) k
private noncomputable def c (k : ℕ) (u : ℝ) : ℝ := besselTerm 1 (u ^ 2 / 4) k / 2

/-- The modified Bessel function of the first kind and order zero. -/
noncomputable def I₀ (u : ℝ) : ℝ := ∑' k, a k u

private noncomputable def C (u : ℝ) : ℝ := ∑' k, c k u

/-- The modified Bessel function of the first kind and order one. -/
noncomputable def I₁ (u : ℝ) : ℝ := u * C u

theorem I₀_eq_series (u : ℝ) :
    I₀ u = ∑' k : ℕ, (u ^ 2 / 4) ^ k / (k.factorial : ℝ) ^ 2 := by
  simp [I₀, a, besselTerm, pow_two]

theorem I₁_eq_series (u : ℝ) :
    I₁ u = u / 2 * ∑' k : ℕ, (u ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial) := by
  unfold I₁ C c
  rw [tsum_div_const]
  simp only [besselTerm, Nat.factorial_one, Nat.cast_one, one_mul, Nat.add_comm 1]
  ring

private theorem a_sum (u : ℝ) : Summable (fun k => a k u) :=
  summable_besselTerm 0 (by positivity)

private theorem c_sum (u : ℝ) : Summable (fun k => c k u) :=
  (summable_besselTerm 1 (by positivity : 0 ≤ u ^ 2 / 4)).div_const 2

private theorem a_nonneg (k : ℕ) (u : ℝ) : 0 ≤ a k u :=
  besselTerm_nonneg 0 k (by positivity)

private theorem c_nonneg (k : ℕ) (u : ℝ) : 0 ≤ c k u :=
  div_nonneg (besselTerm_nonneg 1 k (by positivity)) (by norm_num)

private theorem a_abs_le (k : ℕ) {u M : ℝ} (hu : |u| ≤ M) : a k u ≤ a k M := by
  have h : u ^ 2 / 4 ≤ M ^ 2 / 4 := by
    rw [← sq_abs u]
    gcongr
  unfold a besselTerm
  gcongr

private theorem c_abs_le (k : ℕ) {u M : ℝ} (hu : |u| ≤ M) : c k u ≤ c k M := by
  have h : u ^ 2 / 4 ≤ M ^ 2 / 4 := by
    rw [← sq_abs u]
    gcongr
  unfold c besselTerm
  gcongr

private theorem hasDeriv_a_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (a (k + 1)) (u * c k u) u := by
  have hu : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (u / 2) u := by
    convert! ((hasDerivAt_id u).pow 2).div_const 4 using 1
    simp
    ring
  have h := (hu.pow (k + 1)).div_const (((k + 1).factorial : ℝ) ^ 2)
  convert! h using 1
  · ext y
    simp [a, besselTerm, pow_two]
  · simp only [c, besselTerm, Nat.cast_one, zero_add, Nat.add_sub_cancel,
      Nat.add_comm 1 k, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    field_simp
    ring

private theorem hasDeriv_u_sq_c (k : ℕ) (u : ℝ) :
    HasDerivAt (fun y => y ^ 2 * c k y) (u * a k u) u := by
  have heq : (fun y => y ^ 2 * c k y) = fun y : ℝ =>
      (y ^ 2 / 4) ^ (k + 1) * 2 / ((k.factorial : ℝ) * (k + 1).factorial) := by
    ext y
    simp [c, besselTerm, pow_succ, Nat.add_comm 1 k]
    ring
  rw [heq]
  have hu : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (u / 2) u := by
    convert! ((hasDerivAt_id u).pow 2).div_const 4 using 1
    simp
    ring
  convert! (((hu.pow (k + 1)).mul_const 2).div_const
    ((k.factorial : ℝ) * (k + 1).factorial)) using 1
  simp only [a, besselTerm, Nat.factorial_zero, Nat.cast_one, zero_add, one_mul,
    Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
  field_simp

private theorem hasDeriv_tsum_local (f g : ℕ → ℝ → ℝ) (x : ℝ)
    (hf : ∀ k y, HasDerivAt (f k) (y * g k y) y)
    (hg : ∀ k y, 0 ≤ g k y) (hmono : ∀ k y M, |y| ≤ M → g k y ≤ g k M)
    (hs : ∀ y, Summable (fun k => g k y)) (hf0 : Summable (fun k => f k 0)) :
    HasDerivAt (fun y => ∑' k, f k y) (x * ∑' k, g k x) x := by
  let M := |x| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  rw [← tsum_mul_left]
  apply hasDerivAt_tsum_of_isPreconnected (t := Ioo (-M) M) (y₀ := (0 : ℝ))
    (g := f) (g' := fun k y => y * g k y) (y := x)
    ((hs M).mul_left M) isOpen_Ioo (convex_Ioo (-M) M).isPreconnected
  · exact fun k y _ => hf k y
  · intro k y hy
    have habs : |y| ≤ M := (abs_le).2 ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg k y)]
    exact mul_le_mul habs (hmono k y M habs) (hg k y) hM.le
  · exact ⟨by linarith, hM⟩
  · exact hf0
  · exact (abs_lt.mp (by dsimp [M]; linarith : |x| < M))

private theorem deriv_I₀ (x : ℝ) : HasDerivAt I₀ (I₁ x) x := by
  have h := hasDeriv_tsum_local (fun k => a (k+1)) c x hasDeriv_a_succ c_nonneg
    (fun k _ _ => c_abs_le k) c_sum ((summable_nat_add_iff 1).2 (a_sum 0))
  have heq : I₀ = fun y => (∑' k, a (k + 1) y) + 1 := by
    ext y
    simpa [a, besselTerm, I₀, add_comm] using (a_sum y).tsum_eq_zero_add
  rw [heq]
  exact h.add_const 1

private theorem deriv_mul_I₁ (x : ℝ) : HasDerivAt (fun y => y * I₁ y) (x * I₀ x) x := by
  have h := hasDeriv_tsum_local (fun k y => y ^ 2 * c k y) a x hasDeriv_u_sq_c a_nonneg
    (fun k _ _ => a_abs_le k) a_sum (by simp)
  simp_rw [tsum_mul_left] at h
  simpa only [I₁, C, I₀, ← mul_assoc, ← pow_two] using h

private theorem deriv_I₁ {x : ℝ} (hx : x ≠ 0) : HasDerivAt I₁ (I₀ x - I₁ x / x) x := by
  have h := (deriv_mul_I₁ x).div (hasDerivAt_id x) hx
  have heq : (fun y => y * I₁ y / y) =ᶠ[𝓝 x] I₁ := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [hy]
  convert! h.congr_of_eventuallyEq heq.symm using 1
  simp only [id_eq]
  field_simp [hx]

private theorem I₀_ge_one (u : ℝ) : 1 ≤ I₀ u :=
  besselPhi_ge_one 0 (by positivity)

private theorem I₀_pos (u : ℝ) : 0 < I₀ u := lt_of_lt_of_le zero_lt_one (I₀_ge_one u)

private theorem C_ge (u : ℝ) : 1/2 + u ^ 2 / 16 ≤ C u := by
  have h := (c_sum u).sum_le_tsum (Finset.range 2) (fun k _ => c_nonneg k u)
  change _ ≤ C u at h
  norm_num [Finset.sum_range_succ, c, besselTerm, Nat.factorial_succ] at h
  linarith

private theorem I₁_pos {u : ℝ} (hu : 0 < u) : 0 < I₁ u := by
  have hc : 0 < C u := by linarith [C_ge u, sq_nonneg u]
  exact mul_pos hu hc

private theorem I₀_gt_one {u : ℝ} (hu : 0 < u) : 1 < I₀ u := by
  have h := (a_sum u).sum_le_tsum (Finset.range 2) (fun k _ => a_nonneg k u)
  change _ ≤ I₀ u at h
  simp [Finset.sum_range_succ, a, besselTerm] at h
  linarith [sq_pos_of_pos hu]

private theorem I₀_zero : I₀ 0 = 1 := by
  rw [I₀, (a_sum _).tsum_eq_zero_add]
  simp [a, besselTerm]

private theorem I₁_zero : I₁ 0 = 0 := by simp [I₁]

/-- Compare each term after the linear term to the previous term. -/
private theorem I₀_sub_one_le (u : ℝ) : I₀ u - 1 ≤ u ^ 2 / 16 * (I₀ u + 3) := by
  have hterm (k : ℕ) : a (k + 2) u ≤ (u ^ 2 / 16) * a (k + 1) u := by
    have h := besselTerm_step_le 0 (k + 1) (x := u ^ 2 / 4) (q := u ^ 2 / 16)
      (by positivity) (by
        simp only [zero_add, Nat.cast_add, Nat.cast_one]
        nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ (k : ℝ) by positivity),
          mul_nonneg (sq_nonneg u) (sq_nonneg (k : ℝ))])
    simpa [a, Nat.add_assoc] using h
  have hs : Summable (fun k => a (k + 1) u) := (summable_nat_add_iff 1).2 (a_sum u)
  have h := ((summable_nat_add_iff 2).2 (a_sum u)).tsum_le_tsum hterm
    (hs.mul_left (u ^ 2 / 16))
  rw [tsum_mul_left] at h
  have h₀ : I₀ u = a 0 u + ∑' k, a (k + 1) u := (a_sum u).tsum_eq_zero_add
  have h₁ := hs.tsum_eq_zero_add
  have h00 : a 0 u = 1 := by simp [a, besselTerm]
  have h01 : a 1 u = u ^ 2 / 4 := by simp [a, besselTerm]
  rw [h00] at h₀
  rw [Nat.zero_add, h01] at h₁
  linarith [congrArg (fun v => u ^ 2 / 16 * v) h₀]

private theorem I₀_le_add_one_mul_C (u : ℝ) : I₀ u ≤ (I₀ u + 1) * C u := by
  have h := mul_le_mul_of_nonneg_left (C_ge u) (by linarith [I₀_ge_one u] : 0 ≤ I₀ u + 1)
  nlinarith [I₀_sub_one_le u, mul_nonneg (sq_nonneg u) (sub_nonneg.mpr (I₀_ge_one u))]

private noncomputable def ratio (u : ℝ) := I₁ u / I₀ u
private noncomputable def ratioSlope (u : ℝ) := 1 - ratio u ^ 2 - ratio u / u

private theorem ratio_pos {u : ℝ} (hu : 0 < u) : 0 < ratio u :=
  div_pos (I₁_pos hu) (I₀_pos u)

private theorem deriv_ratio {u : ℝ} (hu : 0 < u) :
    HasDerivAt ratio (ratioSlope u) u := by
  have h := (deriv_I₁ hu.ne').div (deriv_I₀ u) (I₀_pos u).ne'
  convert! h using 1
  unfold ratioSlope ratio
  field_simp [(I₀_pos u).ne', hu.ne']
  ring

private theorem continuous_I₀ : Continuous I₀ :=
  continuous_iff_continuousAt.mpr fun u => (deriv_I₀ u).continuousAt

private theorem continuous_I₁ : Continuous I₁ := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    -- The series for C is bounded on [-1, 1].
    have hC : ∀ y : ℝ, |y| ≤ 1 → C y ≤ C 1 := fun y hy =>
      (c_sum y).tsum_le_tsum (fun k => c_abs_le k hy) (c_sum 1)
    have hnon : ∀ y : ℝ, 0 ≤ C y := fun y => tsum_nonneg fun k => c_nonneg k y
    rw [ContinuousAt, I₁_zero]
    have hbound : ∀ᶠ y : ℝ in 𝓝 0, ‖I₁ y‖ ≤ ‖y‖ * C 1 := by
      have hy : ∀ᶠ y : ℝ in 𝓝 0, |y| < (1 : ℝ) :=
        (continuous_abs.continuousAt (x := (0 : ℝ))).eventually_lt
          (continuousAt_const (y := (1 : ℝ))) (by norm_num)
      filter_upwards [hy] with y hy
      rw [I₁, norm_mul, Real.norm_eq_abs (C y), abs_of_nonneg (hnon y)]
      exact mul_le_mul_of_nonneg_left (hC y hy.le) (norm_nonneg y)
    exact squeeze_zero_norm' hbound (by simpa using
      (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto.mul_const (C 1))
  · exact (deriv_I₁ hu).continuousAt

private theorem continuous_ratio : Continuous ratio :=
  continuous_I₁.div continuous_I₀ fun u => (I₀_pos u).ne'

private noncomputable def determinant (u : ℝ) :=
  u * (I₀ u ^ 2 - I₁ u ^ 2) - I₀ u * I₁ u

private theorem deriv_determinant {u : ℝ} (hu : 0 < u) :
    HasDerivAt determinant (I₀ u * (I₁ u / u)) u := by
  have hA := deriv_I₀ u
  have hB := deriv_I₁ hu.ne'
  have h := ((hasDerivAt_id u).mul ((hA.pow 2).sub (hB.pow 2))).sub (hA.mul hB)
  convert! h using 1
  simp only [id_eq, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hu.ne']
  ring

private theorem ratioSlope_bound {u : ℝ} (hu : 0 < u) :
    ratio u / I₀ u ≤ u * ratioSlope u := by
  have hderiv : ∀ v ∈ Ioo 0 u, 0 ≤ deriv (fun v => determinant v - I₁ v) v := by
    intro v hv
    have hp : 0 < v := hv.1
    change 0 ≤ deriv (determinant - I₁) v
    rw [((deriv_determinant hp).sub (deriv_I₁ hp.ne')).deriv]
    have heq : I₁ v / v = C v := by simp [I₁, hp.ne']
    rw [heq]
    linarith [I₀_le_add_one_mul_C v]
  have hc : Continuous (fun v => determinant v - I₁ v) := by
    exact ((continuous_id.mul ((continuous_I₀.pow 2).sub (continuous_I₁.pow 2))).sub
      (continuous_I₀.mul continuous_I₁)).sub continuous_I₁
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hc.continuousOn
    (fun v hv => by
      rw [interior_Icc] at hv
      exact ((deriv_determinant hv.1).sub (deriv_I₁ hv.1.ne')).differentiableAt.differentiableWithinAt)
    (by simpa only [interior_Icc] using hderiv)
  have h := hm (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu.le
  simp [determinant, I₀_zero, I₁_zero] at h
  apply (le_of_mul_le_mul_right · (sq_pos_of_pos (I₀_pos u)))
  have hl : ratio u / I₀ u * I₀ u ^ 2 = I₁ u := by
    unfold ratio
    field_simp [(I₀_pos u).ne']
  have hr : u * ratioSlope u * I₀ u ^ 2 = determinant u := by
    unfold ratioSlope ratio determinant
    field_simp [(I₀_pos u).ne', hu.ne']
  rw [hl, hr]
  exact h

private noncomputable def Q (u : ℝ) := u * ratio u - log (I₀ u)

private theorem Q_bound {u : ℝ} (hu : 0 < u) : 1 - (I₀ u)⁻¹ ≤ Q u := by
  let f := fun v : ℝ => Q v - (1 - (I₀ v)⁻¹)
  have hd (v : ℝ) (hv : 0 < v) : HasDerivAt f (v * ratioSlope v - ratio v / I₀ v) v := by
    have hR := deriv_ratio hv
    have hA := deriv_I₀ v
    have h := (((hasDerivAt_id v).mul hR).sub (hA.log (I₀_pos v).ne')).sub
      ((hA.inv (I₀_pos v).ne').const_sub 1)
    convert! h using 1
    simp only [ratio, id_eq]
    ring
  have hc : Continuous f := by
    unfold f Q
    exact ((continuous_id.mul continuous_ratio).sub
      (continuous_I₀.log fun v => (I₀_pos v).ne')).sub
      (continuous_const.sub (continuous_I₀.inv₀ fun v => (I₀_pos v).ne'))
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hc.continuousOn
    (fun v hv => by
      rw [interior_Icc] at hv
      exact (hd v hv.1).differentiableAt.differentiableWithinAt)
    (fun v hv => by
      rw [interior_Icc] at hv
      rw [(hd v hv.1).deriv]
      exact sub_nonneg.mpr (ratioSlope_bound hv.1))
  have h := hm (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu.le
  have h0 : f 0 = 0 := by simp [f, Q, I₀_zero]
  rw [h0] at h
  exact sub_nonneg.mp h

private theorem ratio_lt_barrier {u : ℝ} (hu : 0 < u) : ratio u < 2*u/(2*u+1) := by
  have hpos := ratio_pos hu
  have hh := ratioSlope_bound hu
  have hR : 0 < ratioSlope u := by
    exact pos_of_mul_pos_right ((div_pos hpos (I₀_pos u)).trans_le hh) hu.le
  have hb : 0 < 2*u+1 := by positivity
  by_contra! h
  have hbpos : 0 ≤ 2*u/(2*u+1) := by positivity
  have hs : (2*u/(2*u+1))^2 ≤ ratio u ^ 2 := by gcongr
  have hd := div_le_div_of_nonneg_right h hu.le
  have he : 1 - (2*u/(2*u+1))^2 - (2*u/(2*u+1))/u = -1/(2*u+1)^2 := by
    field_simp
    ring
  have hneg : -1/(2*u+1)^2 < 0 := div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hb)
  unfold ratioSlope at hR
  linarith

private theorem I₁_le_I₀ {u : ℝ} (hu : 0 < u) : I₁ u ≤ I₀ u := by
  have hb : 2*u/(2*u+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact (div_le_one (I₀_pos u)).mp ((ratio_lt_barrier hu).trans hb).le

private theorem exp_scaled_I₀_sq {u : ℝ} (hu : 0 < u) :
    (2*u+1) * (exp (-u) * I₀ u)^2 ≤ 1 := by
  let f := fun v : ℝ => (2*v+1) * (exp (-v) * I₀ v)^2
  have hd (v : ℝ) : HasDerivAt f
      (2 * (exp (-v) * I₀ v)^2 + (2*v+1) * 2 * (exp (-v) * I₀ v) *
        (exp (-v) * (I₁ v - I₀ v))) v := by
    have h1 := (((hasDerivAt_id v).const_mul 2).add_const 1)
    have h2 := ((hasDerivAt_id v).neg.exp).mul (deriv_I₀ v)
    convert! h1.mul (h2.pow 2) using 1
    simp
    ring
  have hc : Continuous f := by
    exact ((continuous_id.const_mul 2).add continuous_const).mul
      (((continuous_exp.comp continuous_id.neg).mul continuous_I₀).pow 2)
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hc.continuousOn
    (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
    (fun v hv => by
      rw [interior_Icc] at hv
      rw [(hd v).deriv]
      have hR := (lt_div_iff₀ (by linarith [hv.1] : 0 < 2*v+1)).mp (ratio_lt_barrier hv.1)
      have h := mul_lt_mul_of_pos_right hR (I₀_pos v)
      have hid : ratio v * (2*v+1) * I₀ v = (2*v+1) * I₁ v := by
        unfold ratio
        field_simp [(I₀_pos v).ne']
      rw [hid] at h
      have he : 0 ≤ 2 * exp (-v)^2 * I₀ v :=
        mul_nonneg (by positivity) (I₀_pos v).le
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos he
        (show (2*v+1)*I₁ v - 2*v*I₀ v ≤ 0 by linarith [h])])
  have h := hm (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu.le
  simpa [f, I₀_zero] using h

/-- The full integrand, with the factor `n` absorbed into it. -/
noncomputable def integrand (n x : ℝ) : ℝ :=
  n * (exp (-x) * I₀ (x / n) ^ (n - 1) * I₁ (x / n))

private theorem continuous_integrand (n : ℝ) : Continuous (integrand n) := by
  have h : Continuous (fun x : ℝ => x / n) := continuous_id.div_const n
  have hp := (continuous_I₀.comp h).rpow_const (p := n-1) fun x =>
    Or.inl (I₀_pos (x / n)).ne'
  exact ((((continuous_exp.comp continuous_id.neg)).mul hp).mul (continuous_I₁.comp h)).const_mul n

private theorem integrand_pos {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    0 < integrand n x := by
  unfold integrand
  exact mul_pos hn (mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos (I₀_pos _) _))
    (I₁_pos (div_pos hx hn)))

private noncomputable def logForm (x n : ℝ) : ℝ :=
  log n - x + n * log (I₀ (x/n)) + log (ratio (x/n))

private theorem logForm_eq {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    logForm x n = log (integrand n x) := by
  have hu := div_pos hx hn
  have hA := I₀_pos (x/n)
  have hB := I₁_pos hu
  unfold logForm integrand ratio
  rw [log_mul hn.ne' (by positivity : exp (-x) * I₀ (x/n) ^ (n-1) * I₁ (x/n) ≠ 0),
    log_mul (by positivity : exp (-x) * I₀ (x/n) ^ (n-1) ≠ 0) hB.ne',
    log_mul (exp_pos _).ne' (rpow_pos_of_pos hA _).ne', log_exp, log_rpow hA,
    log_div hB.ne' hA.ne']
  ring

private theorem deriv_logForm {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    HasDerivAt (logForm x)
      (-Q (x/n) + (1 - (x/n) * ratioSlope (x/n) / ratio (x/n)) / n) n := by
  have hu := div_pos hx hn
  have hU : HasDerivAt (fun v => x/v) (-(x/n)/n) n := by
    convert! (hasDerivAt_const n x).div (hasDerivAt_id n) hn.ne' using 1
    simp only [id_eq]
    field_simp [hn.ne']
    ring
  have hA := ((deriv_I₀ (x/n)).log (I₀_pos (x/n)).ne').comp n hU
  have hR := ((deriv_ratio hu).log (ratio_pos hu).ne').comp n hU
  have h := (((hasDerivAt_id n).log hn.ne').sub_const x).add
    ((hasDerivAt_id n).mul hA) |>.add hR
  convert! h using 1
  simp only [Q, ratio, id_eq, Function.comp_apply]
  field_simp [hn.ne', (I₀_pos (x/n)).ne', (I₁_pos hu).ne']
  ring

/-- Strict comparison of the integrands at every positive integration variable. -/
theorem integrand_strictAntiOn {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun n => integrand n x) (Ioi 1) := by
  have hlog : StrictAntiOn (logForm x) (Ioi 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (1 : ℝ))
    · exact fun n hn => (deriv_logForm (lt_trans zero_lt_one (show 1 < n from hn)) hx)
        |>.continuousAt.continuousWithinAt
    · intro n hn
      rw [interior_Ioi] at hn
      have hn1 : 1 < n := hn
      have hn0 : 0 < n := by linarith
      have hu := div_pos hx hn0
      rw [(deriv_logForm hn0 hx).deriv]
      have hR : (I₀ (x/n))⁻¹ ≤ (x/n) * ratioSlope (x/n) / ratio (x/n) := by
        apply (le_div_iff₀ (ratio_pos hu)).mpr
        simpa only [div_eq_mul_inv, mul_comm] using ratioSlope_bound hu
      have hP : 0 < 1 - (I₀ (x/n))⁻¹ := by
        rw [inv_eq_one_div]
        exact sub_pos.mpr ((div_lt_one (I₀_pos _)).mpr (I₀_gt_one hu))
      apply lt_of_le_of_lt (b := -(1 - (I₀ (x/n))⁻¹) + (1 - (I₀ (x/n))⁻¹)/n)
      · exact add_le_add (neg_le_neg (Q_bound hu))
          (div_le_div_of_nonneg_right (sub_le_sub_left hR 1) hn0.le)
      · have h := (div_lt_iff₀ hn0).mpr (by nlinarith [mul_pos hP (sub_pos.mpr hn1)] :
            1 - (I₀ (x/n))⁻¹ < (1 - (I₀ (x/n))⁻¹) * n)
        linarith
  intro n hn m hm hnm
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have h := hlog hn hm hnm
  rw [logForm_eq hm0 hx, logForm_eq hn0 hx] at h
  exact (log_lt_log_iff (integrand_pos hm0 hx) (integrand_pos hn0 hx)).mp h

private theorem integrand_le_tail {n x : ℝ} (hn : 2 < n) (hx : 0 < x) :
    integrand n x ≤ (n * (n / 2) ^ (n / 2)) * x ^ (-n/2) := by
  have hn0 : 0 < n := by linarith
  let u := x/n
  have hu : 0 < u := div_pos hx hn0
  let w := exp (-u) * I₀ u
  have hw : 0 < w := mul_pos (exp_pos _) (I₀_pos _)
  have hwu : w^2 ≤ (n/2) / x := by
    have h₁ := exp_scaled_I₀_sq hu
    change (2*u+1)*w^2 ≤ 1 at h₁
    have h₂ : (2*u)*w^2 ≤ 1 := by nlinarith only [h₁, sq_nonneg w]
    apply (le_div_iff₀ hx).mpr
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ n/2 by positivity)
    convert h₃ using 1
    · dsimp [u]
      field_simp
    · ring
  have hpow := rpow_le_rpow (sq_nonneg w) hwu (show 0 ≤ n / 2 by positivity)
  have hexp : exp (-u) ^ n = exp (-x) := by
    rw [rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    dsimp [u]
    field_simp
  calc
    integrand n x ≤ n * (exp (-x) * I₀ u ^ (n-1) * I₀ u) := by
      unfold integrand
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (I₁_le_I₀ hu)
          (mul_nonneg (exp_pos _).le (rpow_nonneg (I₀_pos _).le _))) hn0.le
    _ = n * w ^ n := by
      dsimp [w]
      rw [mul_rpow (exp_pos _).le (I₀_pos _).le, hexp, mul_assoc,
        ← rpow_add_one (I₀_pos _).ne', sub_add_cancel]
    _ = n * (w ^ (2 : ℕ)) ^ (n/2) := by
      rw [← rpow_natCast, ← rpow_mul hw.le]
      congr 2
      norm_num
      ring
    _ ≤ n * ((n/2) / x) ^ (n/2) := mul_le_mul_of_nonneg_left hpow hn0.le
    _ = _ := by
      rw [div_rpow (by positivity) hx.le, show -n/2 = -(n/2) by ring, rpow_neg hx.le]
      ring

/-- Convergence on the whole positive half-line for every real `n > 2`. -/
theorem integrable_integrand {n : ℝ} (hn : 2 < n) : IntegrableOn (integrand n) (Ioi 0) := by
  have hcont := continuous_integrand n
  have hnear : IntegrableOn (integrand n) (Ioc 0 1) :=
    (hcont.intervalIntegrable (μ := volume) 0 1).1
  have htail := (integrableOn_Ioi_rpow_of_lt (a := -n/2) (c := 1)
    (by linarith) zero_lt_one).const_mul (n * (n/2) ^ (n/2))
  have hfar : IntegrableOn (integrand n) (Ioi 1) := by
    refine htail.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1 : ℝ)) measurableSet_Ioi]
      with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_pos (integrand_pos (by linarith) hx0)]
    exact integrand_le_tail hn hx0
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  exact ⟨hnear, hfar⟩

/-- The integral in MathOverflow question 239819, extended to real parameters. -/
noncomputable def psi (n : ℝ) := ∫ x in Ioi (0 : ℝ), integrand n x

/-- The formulation with the parameter outside the integral, as in the question. -/
theorem psi_eq_original (n : ℝ) :
    psi n = n * ∫ x in Ioi (0 : ℝ), exp (-x) * I₀ (x / n) ^ (n - 1) * I₁ (x / n) := by
  simp only [psi, integrand, integral_const_mul]

/-- Strict monotonicity for real parameters greater than two. -/
theorem psi_strictAntiOn : StrictAntiOn psi (Ioi 2) := by
  intro n hn m hm hnm
  have hn2 : 2 < n := hn
  have hm2 : 2 < m := hm
  have hi := (integrable_integrand hn2).sub (integrable_integrand hm2)
  have hp : ∀ x ∈ Ioi (0 : ℝ), 0 < integrand n x - integrand m x := by
    intro x hx
    exact sub_pos.mpr (integrand_strictAntiOn hx (show 1 < n by linarith)
      (show 1 < m by linarith) hnm)
  have hpos : 0 < ∫ x in Ioi (0 : ℝ), integrand n x - integrand m x := by
    apply (integral_pos_iff_support_of_nonneg_ae ?_ hi).mpr
    · have hs : MeasurableSet (Function.support (fun x => integrand n x - integrand m x)) :=
        ((continuous_integrand n).sub (continuous_integrand m)).isOpen_support.measurableSet
      change 0 < (volume.restrict (Ioi (0 : ℝ))) (Function.support (fun x => integrand n x - integrand m x))
      rw [Measure.restrict_apply hs]
      have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun x => integrand n x - integrand m x) :=
        fun x hx => (hp x hx).ne'
      rw [inter_eq_right.mpr hsub]
      simp
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
        with x hx using (hp x hx).le
  rw [integral_sub (integrable_integrand hn2) (integrable_integrand hm2)] at hpos
  exact sub_pos.mp hpos

/-- The exact requested inequality, including all real `n ≥ 3`. -/
theorem mo_239819 (n : ℝ) (hn : 3 ≤ n) : psi (n + 1) < psi n :=
  psi_strictAntiOn (show 2 < n by linarith) (show 2 < n + 1 by linarith) (by linarith)

theorem mo_239819_nat (n : ℕ) (hn : 3 ≤ n) : psi ((n + 1 : ℕ) : ℝ) < psi (n : ℝ) := by
  simpa only [Nat.cast_add, Nat.cast_one] using mo_239819 (n : ℝ) (by exact_mod_cast hn)

end AutoResearch.Mo239819

-- Match the reviewed statement via the two defining series and the integral formula.
theorem OMA.solution : type_of% @OMA.S_mo_239819.main := by
  have eqPsi (n : ℝ) : OMA.S_mo_239819.psi n = AutoResearch.Mo239819.psi n := by
    rw [AutoResearch.Mo239819.psi_eq_original]
    simp only [OMA.S_mo_239819.psi, OMA.S_mo_239819.besselI0, OMA.S_mo_239819.besselI1,
      AutoResearch.Mo239819.I₀_eq_series, AutoResearch.Mo239819.I₁_eq_series]
  intro n hn m hm hnm
  rw [eqPsi m, eqPsi n]
  exact AutoResearch.Mo239819.psi_strictAntiOn
    (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hn)
    (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hm) hnm
