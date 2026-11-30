import OMAStatements.S_arxiv_2407_06929
import Mathlib

open scoped Real
open Complex

namespace WH

/-- scaled filter transfer function -/
noncomputable def Bhat (z : ℂ) : ℂ :=
  (1 / (π : ℂ)) * ∫ s in (0:ℝ)..(2 * π), ((Real.cos s - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))

/-- parabolic distance (copy of the statement's `pd`) -/
noncomputable def pd (z₁ z₂ : ℂ) : ℝ :=
  |(z₁ - z₂).re| + (2 * Real.pi ^ 2 - 3) / (12 * Real.pi) * |(z₁ - z₂).im| ^ 2

/-! ### Package B1 -/

lemma integral_exp_c (c : ℂ) (hc : c ≠ 0) :
    ∫ s in (0:ℝ)..(2 * π), Complex.exp (c * (s : ℂ)) = (Complex.exp (2 * π * c) - 1) / c := by
  rw [integral_exp_mul_complex hc]
  have h1 : c * (((2 * π : ℝ)) : ℂ) = 2 * π * c := by push_cast; ring
  rw [h1]
  simp

lemma Bhat_closed (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ Complex.I) (h2 : z ≠ -Complex.I) :
    Bhat z = (3 * z ^ 2 - 1) * (Complex.exp (2 * π * z) - 1) / (4 * π * z * (z ^ 2 + 1)) := by
  have hp : z + I ≠ 0 := by
    intro h; apply h2; linear_combination h
  have hm : z - I ≠ 0 := by
    intro h; apply h1; linear_combination h
  have key : ∀ s : ℝ, ((Real.cos s - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (s : ℂ)) =
      (1 / 2) * Complex.exp ((z + I) * (s : ℂ)) + (1 / 2) * Complex.exp ((z - I) * (s : ℂ))
        - (1 / 4) * Complex.exp (z * (s : ℂ)) := by
    intro s
    rw [show (z + I) * (s : ℂ) = z * s + s * I by ring,
      show (z - I) * (s : ℂ) = z * s + (-(s : ℂ) * I) by ring, Complex.exp_add, Complex.exp_add]
    push_cast
    rw [Complex.cos]
    ring
  have hEp : Complex.exp (2 * π * (z + I)) = Complex.exp (2 * π * z) := by
    rw [show 2 * (π : ℂ) * (z + I) = 2 * π * z + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hEm : Complex.exp (2 * π * (z - I)) = Complex.exp (2 * π * z) := by
    rw [show 2 * (π : ℂ) * (z - I) = 2 * π * z - 2 * π * I by ring, Complex.exp_sub,
      Complex.exp_two_pi_mul_I, div_one]
  unfold Bhat
  simp_rw [key]
  have ci : ∀ c : ℂ, IntervalIntegrable (fun s : ℝ => Complex.exp (c * (s : ℂ)))
      MeasureTheory.volume 0 (2 * π) := by
    intro c
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_exp_c _ hp, integral_exp_c _ hm,
    integral_exp_c _ h0, hEp, hEm]
  · have hz2 : z ^ 2 + 1 = (z + I) * (z - I) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hz2]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · exact (ci _).const_mul _
  · exact (ci _).const_mul _
  · exact ((ci _).const_mul _).add ((ci _).const_mul _)
  · exact (ci _).const_mul _

lemma Bhat_conj (z : ℂ) : Bhat (starRingEnd ℂ z) = starRingEnd ℂ (Bhat z) := by
  unfold Bhat
  rw [map_mul, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  · simp
  · congr 1
    funext s
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

lemma Bhat_decay : ∃ R0 : ℝ, 2 ≤ R0 ∧ ∀ z : ℂ, z.re ≤ 0 → R0 ≤ ‖z‖ → ‖Bhat z‖ ≤ 3 / 4 := by
  refine ⟨2, le_refl _, fun z hz hR => ?_⟩
  have h0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hR; norm_num at hR
  have h1 : z ≠ I := by
    intro h; rw [h, Complex.norm_I] at hR; norm_num at hR
  have h2 : z ≠ -I := by
    intro h; rw [h, norm_neg, Complex.norm_I] at hR; norm_num at hR
  rw [Bhat_closed z h0 h1 h2]
  have hE : ‖Complex.exp (2 * π * z) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (2 * π * z) - 1‖ ≤ ‖Complex.exp (2 * π * z)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        gcongr
        · rw [Complex.norm_exp]
          apply Real.exp_le_one_iff.mpr
          have : (2 * (π : ℂ) * z).re = 2 * π * z.re := by
            simp
          rw [this]
          nlinarith [Real.pi_pos]
        · simp
      _ = 2 := by norm_num
  have hA : ‖3 * z ^ 2 - 1‖ ≤ 3 * ‖z‖ ^ 2 + 1 := by
    calc ‖3 * z ^ 2 - 1‖ ≤ ‖3 * z ^ 2‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 3 * ‖z‖ ^ 2 + 1 := by simp [norm_pow]
  have hB : ‖z‖ ^ 2 - 1 ≤ ‖z ^ 2 + 1‖ := by
    have : ‖z‖ ^ 2 = ‖(z ^ 2 + 1) + (-1)‖ := by rw [← norm_pow]; ring_nf
    have h2 := norm_add_le (z ^ 2 + 1) (-1)
    rw [norm_neg, norm_one] at h2
    linarith
  have hN : ‖(4 : ℂ) * π * z * (z ^ 2 + 1)‖ = 4 * π * ‖z‖ * ‖z ^ 2 + 1‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [norm_div, norm_mul, hN]
  have hB3 : 3 ≤ ‖z ^ 2 + 1‖ := by nlinarith
  have hden : 0 < 4 * π * ‖z‖ * ‖z ^ 2 + 1‖ := by
    have := Real.pi_pos
    positivity
  rw [div_le_iff₀ hden]
  have hpi := Real.pi_gt_three
  have h3 : ‖3 * z ^ 2 - 1‖ * ‖Complex.exp (2 * π * z) - 1‖ ≤ (3 * ‖z‖ ^ 2 + 1) * 2 :=
    mul_le_mul hA hE (norm_nonneg _) (by positivity)
  have h4 : 9 * ‖z‖ * (‖z‖ ^ 2 - 1) ≤ 3 * π * ‖z‖ * ‖z ^ 2 + 1‖ := by
    have hr0 : 0 ≤ ‖z‖ := norm_nonneg _
    have : 3 * ‖z‖ * (‖z‖ ^ 2 - 1) ≤ π * ‖z‖ * ‖z ^ 2 + 1‖ := by
      have e1 : 3 * (‖z‖ ^ 2 - 1) ≤ π * ‖z ^ 2 + 1‖ := by nlinarith
      nlinarith
    linarith
  nlinarith

/-! ### Taylor bound for sine -/

lemma nonneg_of_deriv_nonneg (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hf y).continuousAt.continuousWithinAt
    · exact fun y _ => (hf y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf y).deriv]
      exact hd y (le_of_lt hy)
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  linarith

lemma cos_le_quartic (x : ℝ) (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := nonneg_of_deriv_nonneg (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (fun x => Real.sin x - (x - x ^ 3 / 6)) (by
      intro x
      have h := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
      exact h.congr_deriv (by norm_num <;> ring)) (by simp) (fun y hy => by linarith [Real.sin_ge_sub_cube hy]) x hx
  try simp only at this
  linarith

lemma sin_le_quintic (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := nonneg_of_deriv_nonneg (fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (by
      intro x
      have h := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
      exact h.congr_deriv (by norm_num <;> ring)) (by simp) (fun y hy => by linarith [cos_le_quartic y hy]) x hx
  try simp only at this
  linarith

lemma Bhat_differentiable : Differentiable ℂ Bhat := by
  intro z0
  have hpi := Real.pi_pos
  have hab : Set.uIoc (0:ℝ) (2 * π) = Set.Ioc 0 (2 * π) := Set.uIoc_of_le (by positivity)
  have hbound : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      t ∈ Set.uIoc (0:ℝ) (2 * π) → ∀ x ∈ Metric.ball z0 1,
      ‖((Real.cos t - 1 / 4 : ℝ) : ℂ) * (Complex.exp (x * (t : ℂ)) * (t : ℂ))‖ ≤
        2 * (2 * π) * Real.exp ((‖z0‖ + 1) * (2 * π)) := by
    refine Filter.Eventually.of_forall (fun t ht x hx => ?_)
    rw [hab] at ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hxn : ‖x‖ ≤ ‖z0‖ + 1 := by
      have := norm_sub_norm_le x z0
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0]
    have hc : |Real.cos t - 1 / 4| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]
    have hre : (x * (t : ℂ)).re ≤ (‖z0‖ + 1) * (2 * π) := by
      have e : (x * (t : ℂ)).re = x.re * t := by simp
      rw [e]
      have h1 : x.re ≤ ‖z0‖ + 1 := (Complex.re_le_norm x).trans hxn
      have h2 : 0 ≤ ‖z0‖ + 1 := by positivity
      nlinarith
    have hexp := Real.exp_le_exp.mpr hre
    calc |Real.cos t - 1 / 4| * (Real.exp (x * (t : ℂ)).re * t)
        ≤ 2 * (Real.exp ((‖z0‖ + 1) * (2 * π)) * (2 * π)) := by
          apply mul_le_mul hc _ (by positivity) (by norm_num)
          exact mul_le_mul hexp ht1 ht0.le (Real.exp_pos _).le
      _ = 2 * (2 * π) * Real.exp ((‖z0‖ + 1) * (2 * π)) := by ring
  have hdiff : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      t ∈ Set.uIoc (0:ℝ) (2 * π) → ∀ x ∈ Metric.ball z0 1,
      HasDerivAt (fun x => ((Real.cos t - 1 / 4 : ℝ) : ℂ) * Complex.exp (x * (t : ℂ)))
        (((Real.cos t - 1 / 4 : ℝ) : ℂ) * (Complex.exp (x * (t : ℂ)) * (t : ℂ))) x := by
    refine Filter.Eventually.of_forall (fun t _ x _ => ?_)
    have h := (((hasDerivAt_id x).mul_const (t : ℂ)).cexp).const_mul
      (((Real.cos t - 1 / 4 : ℝ) : ℂ))
    simp only [id, one_mul] at h
    exact h
  have hc1 : ∀ x : ℂ, Continuous (fun s : ℝ => ((Real.cos s - 1 / 4 : ℝ) : ℂ) *
      Complex.exp (x * (s : ℂ))) := fun x => by fun_prop
  have hc2 : Continuous (fun s : ℝ => ((Real.cos s - 1 / 4 : ℝ) : ℂ) *
      (Complex.exp (z0 * (s : ℂ)) * (s : ℂ))) := by fun_prop
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * π)
    (F := fun z (s : ℝ) => ((Real.cos s - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (s : ℂ)))
    (F' := fun z (s : ℝ) => ((Real.cos s - 1 / 4 : ℝ) : ℂ) *
      (Complex.exp (z * (s : ℂ)) * (s : ℂ)))
    (x₀ := z0) (s := Metric.ball z0 1)
    (bound := fun _ => 2 * (2 * π) * Real.exp ((‖z0‖ + 1) * (2 * π)))
    (Metric.ball_mem_nhds z0 one_pos)
    (Filter.Eventually.of_forall (fun x => (hc1 x).aestronglyMeasurable))
    ((hc1 z0).intervalIntegrable _ _) hc2.aestronglyMeasurable hbound
    intervalIntegrable_const hdiff
  show DifferentiableAt ℂ (fun z => (1 / (π : ℂ)) * ∫ s in (0:ℝ)..(2 * π),
    ((Real.cos s - 1 / 4 : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))) z0
  exact key.2.differentiableAt.const_mul _

lemma Bhat_zero : Bhat 0 = -1 / 2 := by
  unfold Bhat
  simp only [zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub
    (Real.continuous_cos.intervalIntegrable _ _) intervalIntegrable_const, integral_cos,
    intervalIntegral.integral_const]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp
  field_simp
  ring

lemma one_sub_sq_ne (y : ℝ) (h1 : y ≠ 1) (h2 : y ≠ -1) : 1 - y ^ 2 ≠ 0 := by
  rw [show 1 - y ^ 2 = (1 - y) * (1 + y) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) (by intro h; apply h2; linarith)

lemma norm_Bhat_imag (y : ℝ) (h0 : y ≠ 0) (h1 : y ≠ 1) (h2 : y ≠ -1) :
    ‖Bhat (y * I)‖ = (3 * y ^ 2 + 1) * |Real.sin (π * y)| / (2 * π * |y| * |1 - y ^ 2|) := by
  have hz0 : (y : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h0) I_ne_zero
  have hz1 : (y : ℂ) * I ≠ I := by
    intro h; apply h1; have := congrArg Complex.im h; simpa using this
  have hz2 : (y : ℂ) * I ≠ -I := by
    intro h; apply h2; have := congrArg Complex.im h; simpa using this
  rw [Bhat_closed _ hz0 hz1 hz2]
  have e1 : 3 * ((y : ℂ) * I) ^ 2 - 1 = ((-(3 * y ^ 2 + 1) : ℝ) : ℂ) := by
    rw [mul_pow, I_sq]; push_cast; ring
  have e2 : ((y : ℂ) * I) ^ 2 + 1 = ((1 - y ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, I_sq]; push_cast; ring
  have e3 : Complex.exp (2 * π * ((y : ℂ) * I)) = Complex.exp (I * ((2 * π * y : ℝ) : ℂ)) := by
    push_cast; ring_nf
  rw [e1, e2, e3]
  simp only [norm_div, norm_mul, Complex.norm_real, norm_I, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal_sub_one, mul_one, abs_neg]
  have h4 : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [h4, show 2 * π * y / 2 = π * y by ring,
    abs_of_pos (by positivity : (0:ℝ) < 3 * y ^ 2 + 1), abs_of_pos Real.pi_pos, abs_two]
  have hy : 0 < |y| := abs_pos.mpr h0
  have hy2 : 0 < |1 - y ^ 2| := abs_pos.mpr (one_sub_sq_ne y h1 h2)
  have := Real.pi_pos
  field_simp
  ring

lemma key_ineq (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1) :
    (3 * a ^ 2 + 1) * |Real.sin (π * a)| < 2 * π * a * |1 - a ^ 2| := by
  have hpi3 := Real.pi_gt_three
  have hpi4 : π < 3.15 := Real.pi_lt_d2
  rcases le_or_gt a (1 / 2) with hA | hA
  · set x := π * a with hx
    have hx0 : 0 < x := by positivity
    have hxa : x ≤ 3.15 * (1 / 2) := by
      rw [hx]; exact mul_le_mul hpi4.le hA ha.le (by norm_num)
    have hxpi : x ≤ π := by
      rw [hx]; nlinarith
    have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0.le hxpi
    have ha2 : a ^ 2 < 1 := by nlinarith
    rw [abs_of_nonneg hs0, abs_of_pos (by linarith : (0:ℝ) < 1 - a ^ 2)]
    have hs := sin_le_quintic x hx0.le
    have hx2 : x ^ 2 ≤ 2.56 := by nlinarith
    have hx4 : x ^ 4 ≤ 2.56 * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)
      nlinarith
    have hq : 1 - x ^ 2 / 6 + x ^ 4 / 120 ≤ 1 - 13 / 90 * x ^ 2 := by nlinarith [sq_nonneg x]
    have hx3 : 9 * a ^ 2 ≤ x ^ 2 := by
      rw [hx, mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)
    have hq2 : 1 - x ^ 2 / 6 + x ^ 4 / 120 ≤ 1 - 13 / 10 * a ^ 2 := by linarith
    have hsa : a ^ 2 ≤ 1 / 4 := by nlinarith
    have hpoly : (3 * a ^ 2 + 1) * (1 - 13 / 10 * a ^ 2) < 2 * (1 - a ^ 2) := by
      nlinarith [sq_nonneg (a ^ 2)]
    have hfin : (3 * a ^ 2 + 1) * (1 - x ^ 2 / 6 + x ^ 4 / 120) < 2 * (1 - a ^ 2) := by
      have : (3 * a ^ 2 + 1) * (1 - x ^ 2 / 6 + x ^ 4 / 120) ≤
          (3 * a ^ 2 + 1) * (1 - 13 / 10 * a ^ 2) :=
        mul_le_mul_of_nonneg_left hq2 (by positivity)
      linarith
    have hsx : Real.sin x ≤ x * (1 - x ^ 2 / 6 + x ^ 4 / 120) := by
      have : x * (1 - x ^ 2 / 6 + x ^ 4 / 120) = x - x ^ 3 / 6 + x ^ 5 / 120 := by ring
      linarith
    calc (3 * a ^ 2 + 1) * Real.sin x
        ≤ (3 * a ^ 2 + 1) * (x * (1 - x ^ 2 / 6 + x ^ 4 / 120)) :=
          mul_le_mul_of_nonneg_left hsx (by positivity)
      _ = x * ((3 * a ^ 2 + 1) * (1 - x ^ 2 / 6 + x ^ 4 / 120)) := by ring
      _ < x * (2 * (1 - a ^ 2)) := mul_lt_mul_of_pos_left hfin hx0
      _ = 2 * π * a * (1 - a ^ 2) := by rw [hx]; ring
  · rcases le_or_gt a (7 / 5) with hB | hB
    · have hd : 0 < |a - 1| := abs_pos.mpr (sub_ne_zero.mpr ha1)
      have hd1 : |a - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      set u := π * |a - 1| with hu
      have hu0 : 0 < u := by positivity
      have hua : u ≤ 3.15 * (1 / 2) := by
        rw [hu]; exact mul_le_mul hpi4.le hd1 hd.le (by norm_num)
      have hsin : |Real.sin (π * a)| = Real.sin u := by
        have e : Real.sin (π * a) = - Real.sin (π * (a - 1)) := by
          rw [show π * a = π * (a - 1) + π by ring, Real.sin_add_pi]
        rw [e, abs_neg]
        rcases le_or_gt 0 (a - 1) with h | h
        · rw [hu, abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (by positivity) (by nlinarith))]
        · rw [hu, abs_of_neg h, show π * (a - 1) = - (π * -(a - 1)) by ring, Real.sin_neg,
            abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
            (by nlinarith))]
      have hrhs : 2 * π * a * |1 - a ^ 2| = 2 * a * (1 + a) * u := by
        rw [hu, show 1 - a ^ 2 = (a - 1) * (-(1 + a)) by ring, abs_mul, abs_neg,
          abs_of_pos (by linarith : (0:ℝ) < 1 + a)]
        ring
      rw [hsin, hrhs]
      have hs := sin_le_quintic u hu0.le
      have hu2 : u ^ 2 ≤ 2.56 := by nlinarith
      have hu4 : u ^ 4 ≤ 2.56 * u ^ 2 := by
        have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg u)
        nlinarith
      have hq : 1 - u ^ 2 / 6 + u ^ 4 / 120 ≤ 1 - 13 / 90 * u ^ 2 := by nlinarith [sq_nonneg u]
      have hu3 : 9 * (a - 1) ^ 2 ≤ u ^ 2 := by
        rw [hu, mul_pow, sq_abs]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg (a - 1))
      have hfin : (3 * a ^ 2 + 1) * (1 - u ^ 2 / 6 + u ^ 4 / 120) < 2 * a * (1 + a) := by
        have h1 : (3 * a ^ 2 + 1) * (1 - u ^ 2 / 6 + u ^ 4 / 120) ≤
            (3 * a ^ 2 + 1) * (1 - 13 / 90 * u ^ 2) := mul_le_mul_of_nonneg_left hq (by positivity)
        have h2 : 0 < (a - 1) ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr ha1)))
        have h3 : 7 / 4 ≤ 3 * a ^ 2 + 1 := by nlinarith
        have h4 : 7 / 4 * (9 * (a - 1) ^ 2) ≤ (3 * a ^ 2 + 1) * u ^ 2 :=
          mul_le_mul h3 hu3 (by positivity) (by positivity)
        nlinarith
      have hsx : Real.sin u ≤ u * (1 - u ^ 2 / 6 + u ^ 4 / 120) := by
        have : u * (1 - u ^ 2 / 6 + u ^ 4 / 120) = u - u ^ 3 / 6 + u ^ 5 / 120 := by ring
        linarith
      calc (3 * a ^ 2 + 1) * Real.sin u
          ≤ (3 * a ^ 2 + 1) * (u * (1 - u ^ 2 / 6 + u ^ 4 / 120)) :=
            mul_le_mul_of_nonneg_left hsx (by positivity)
        _ = u * ((3 * a ^ 2 + 1) * (1 - u ^ 2 / 6 + u ^ 4 / 120)) := by ring
        _ < u * (2 * a * (1 + a)) := mul_lt_mul_of_pos_left hfin hu0
        _ = 2 * a * (1 + a) * u := by ring
    · have hs : |Real.sin (π * a)| ≤ 1 := Real.abs_sin_le_one _
      rw [abs_of_neg (by nlinarith : 1 - a ^ 2 < 0)]
      have hd : 0 < a - 7 / 5 := by linarith
      have h1 : 3 * a ^ 2 + 1 < 6 * a * (a ^ 2 - 1) := by
        nlinarith [mul_pos hd hd, mul_pos (mul_pos hd hd) hd]
      have h5 : 0 < a * (a ^ 2 - 1) := mul_pos ha (by nlinarith)
      calc (3 * a ^ 2 + 1) * |Real.sin (π * a)| ≤ 3 * a ^ 2 + 1 := by
            have : 0 ≤ 3 * a ^ 2 + 1 := by positivity
            nlinarith [abs_nonneg (Real.sin (π * a))]
        _ < 6 * a * (a ^ 2 - 1) := h1
        _ ≤ 2 * π * a * -(1 - a ^ 2) := by nlinarith

lemma Bhat_imag_axis_lt (y : ℝ) (h1 : y ≠ 1) (h2 : y ≠ -1) : ‖Bhat (y * Complex.I)‖ < 1 := by
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0]
    simp only [Complex.ofReal_zero, zero_mul]
    rw [Bhat_zero]
    norm_num
  · rw [norm_Bhat_imag y h0 h1 h2]
    have hy : 0 < |y| := abs_pos.mpr h0
    have hy1 : |y| ≠ 1 := by
      intro h
      rcases (abs_eq zero_le_one).mp h with h | h
      · exact h1 h
      · exact h2 h
    have hk := key_ineq |y| hy hy1
    rw [sq_abs] at hk
    have hs : |Real.sin (π * |y|)| = |Real.sin (π * y)| := by
      rcases abs_choice y with h | h <;> rw [h]
      rw [mul_neg, Real.sin_neg, abs_neg]
    rw [hs] at hk
    have hy2 : 0 < |1 - y ^ 2| := abs_pos.mpr (one_sub_sq_ne y h1 h2)
    have hden : 0 < 2 * π * |y| * |1 - y ^ 2| := by
      have := Real.pi_pos
      positivity
    rw [div_lt_one hden]
    exact hk

lemma Bhat_imag_axis_le (y : ℝ) : ‖Bhat (y * Complex.I)‖ ≤ 1 := by
  have hc : Continuous (fun y : ℝ => ‖Bhat ((y : ℂ) * I)‖) :=
    (Bhat_differentiable.continuous.comp (by fun_prop)).norm
  have hcl : IsClosed {y : ℝ | ‖Bhat ((y : ℂ) * I)‖ ≤ 1} := isClosed_le hc continuous_const
  have hd : Dense (Set.univ \ ({1, -1} : Set ℝ)) := dense_univ.sdiff_finite (Set.toFinite _)
  have hsub : Set.univ \ ({1, -1} : Set ℝ) ⊆ {y : ℝ | ‖Bhat ((y : ℂ) * I)‖ ≤ 1} := by
    rintro x ⟨-, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact (Bhat_imag_axis_lt x hx.1 hx.2).le
  have := hcl.closure_subset_iff.mpr hsub
  rw [hd.closure_eq] at this
  exact this (Set.mem_univ y)


lemma poly_far (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1 / 4) :
    (3 * b + 1) * (1 - (157 / 50) ^ 2 * b / 6 + (157 / 50) ^ 4 * b ^ 2 / 120) ≤ 3 / 2 * (1 - b) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sub_nonneg.mpr h1)]

lemma poly_Q (u : ℝ) (h1 : -1 / 2 ≤ u) (h2 : u ≤ 1 / 2) :
    0 ≤ (4 * ((157 / 50) ^ 2 / 6) - 5) + (6 * ((157 / 50) ^ 2 / 6) - 6) * u
      + (3 * ((157 / 50) ^ 2 / 6) - 2) * u ^ 2
      - (157 / 50) ^ 4 / 120 * (4 * u ^ 2 + 6 * u ^ 3 + 3 * u ^ 4) := by
  have ha : 0 ≤ u + 1 / 2 := by linarith
  have hb : 0 ≤ 1 / 2 - u := by linarith
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (sq_nonneg u),
    mul_nonneg (mul_nonneg ha ha) hb, mul_nonneg (mul_nonneg ha hb) hb, sq_nonneg u,
    mul_nonneg ha (sq_nonneg u), mul_nonneg hb (sq_nonneg u)]

lemma poly_near (u : ℝ) (h1 : -1 / 2 ≤ u) (h2 : u ≤ 1 / 2) :
    (4 + 6 * u + 3 * u ^ 2) * (1 - (157 / 50) ^ 2 * u ^ 2 / 6 + (157 / 50) ^ 4 * u ^ 4 / 120)
      ≤ (1 - u ^ 2) * (4 + 6 * u + 2 * u ^ 2) := by
  have hQ := mul_nonneg (sq_nonneg u) (poly_Q u h1 h2)
  nlinarith [hQ]

lemma g_mono (w : ℝ) (hw : 0 ≤ w) (hw2 : w ≤ 1 / 2) :
    1 - (Real.pi * w) ^ 2 / 6 + (Real.pi * w) ^ 4 / 120 ≤
      1 - ((157 / 50) * w) ^ 2 / 6 + ((157 / 50) * w) ^ 4 / 120 := by
  have hp1 : (157 / 50 : ℝ) < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; linarith
  have hp2 : Real.pi < 3.15 := Real.pi_lt_d2
  set P := (Real.pi * w) ^ 2 with hP
  set C := ((157 / 50) * w) ^ 2 with hC
  have hCP : C ≤ P := by
    rw [hP, hC]; apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right hp1.le hw
  have hPb : P ≤ 3 := by
    rw [hP, mul_pow]
    have : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hp2.le 2
    have : w ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have e1 : (Real.pi * w) ^ 4 = P ^ 2 := by rw [hP]; ring
  have e2 : ((157 / 50) * w) ^ 4 = C ^ 2 := by rw [hC]; ring
  rw [e1, e2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hCP) (by linarith : (0:ℝ) ≤ 20 - (P + C))]

lemma far_ineq (a : ℝ) (ha : 0 < a) (hA : a < 1 / 2 ∨ 3 / 2 < a) :
    (3 * a ^ 2 + 1) * |Real.sin (π * a)| ≤ 3 / 4 * (2 * π * a * |1 - a ^ 2|) := by
  have hpi3 := Real.pi_gt_three
  rcases hA with hA | hA
  · set x := π * a with hx
    have hx0 : 0 < x := by positivity
    have hxpi : x ≤ π := by rw [hx]; nlinarith
    have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0.le hxpi
    have ha2 : a ^ 2 < 1 := by nlinarith
    rw [abs_of_nonneg hs0, abs_of_pos (by linarith : (0:ℝ) < 1 - a ^ 2)]
    have hs := sin_le_quintic x hx0.le
    have hg := g_mono a ha.le hA.le
    rw [← hx] at hg
    have hp := poly_far (a ^ 2) (sq_nonneg a) (by nlinarith)
    have hp' : (3 * a ^ 2 + 1) * (1 - ((157 / 50) * a) ^ 2 / 6 + ((157 / 50) * a) ^ 4 / 120)
        ≤ 3 / 2 * (1 - a ^ 2) := by linear_combination hp
    have hsx : Real.sin x ≤ x * (1 - x ^ 2 / 6 + x ^ 4 / 120) := by
      have : x * (1 - x ^ 2 / 6 + x ^ 4 / 120) = x - x ^ 3 / 6 + x ^ 5 / 120 := by ring
      linarith
    calc (3 * a ^ 2 + 1) * Real.sin x
        ≤ (3 * a ^ 2 + 1) * (x * (1 - ((157 / 50) * a) ^ 2 / 6 + ((157 / 50) * a) ^ 4 / 120)) :=
          mul_le_mul_of_nonneg_left (hsx.trans (mul_le_mul_of_nonneg_left hg hx0.le))
            (by positivity)
      _ = x * ((3 * a ^ 2 + 1) * (1 - ((157 / 50) * a) ^ 2 / 6 + ((157 / 50) * a) ^ 4 / 120)) := by
          ring
      _ ≤ x * (3 / 2 * (1 - a ^ 2)) := mul_le_mul_of_nonneg_left hp' hx0.le
      _ = 3 / 4 * (2 * π * a * (1 - a ^ 2)) := by rw [hx]; ring
  · have hs : |Real.sin (π * a)| ≤ 1 := Real.abs_sin_le_one _
    rw [abs_of_neg (by nlinarith : 1 - a ^ 2 < 0)]
    have hd : 0 < a - 3 / 2 := by linarith
    have h1 : 3 * a ^ 2 + 1 ≤ 9 / 2 * a * (a ^ 2 - 1) := by
      nlinarith [mul_pos hd hd, mul_pos (mul_pos hd hd) hd]
    have h5 : 0 < a * (a ^ 2 - 1) := mul_pos ha (by nlinarith)
    calc (3 * a ^ 2 + 1) * |Real.sin (π * a)| ≤ 3 * a ^ 2 + 1 := by
          have : 0 ≤ 3 * a ^ 2 + 1 := by positivity
          nlinarith [abs_nonneg (Real.sin (π * a))]
      _ ≤ 9 / 2 * a * (a ^ 2 - 1) := h1
      _ ≤ 3 / 4 * (2 * π * a * -(1 - a ^ 2)) := by nlinarith

lemma near_ineq (a : ℝ) (hd1 : |a - 1| ≤ 1 / 2) (ha1 : a ≠ 1) :
    (3 * a ^ 2 + 1) * |Real.sin (π * a)| ≤ (1 - (a - 1) ^ 2) * (2 * π * a * |1 - a ^ 2|) := by
  have hpi3 := Real.pi_gt_three
  have hpi4 : π < 3.15 := Real.pi_lt_d2
  have hd : 0 < |a - 1| := abs_pos.mpr (sub_ne_zero.mpr ha1)
  have hab := abs_le.mp hd1
  set u := π * |a - 1| with hu
  have hu0 : 0 < u := by positivity
  have hsin : |Real.sin (π * a)| = Real.sin u := by
    have e : Real.sin (π * a) = - Real.sin (π * (a - 1)) := by
      rw [show π * a = π * (a - 1) + π by ring, Real.sin_add_pi]
    rw [e, abs_neg]
    rcases le_or_gt 0 (a - 1) with h | h
    · rw [hu, abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by positivity) (by nlinarith))]
    · rw [hu, abs_of_neg h, show π * (a - 1) = - (π * -(a - 1)) by ring, Real.sin_neg,
        abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
        (by nlinarith))]
  have hrhs : 2 * π * a * |1 - a ^ 2| = 2 * a * (1 + a) * u := by
    rw [hu, show 1 - a ^ 2 = (a - 1) * (-(1 + a)) by ring, abs_mul, abs_neg,
      abs_of_pos (by linarith : (0:ℝ) < 1 + a)]
    ring
  rw [hsin, hrhs]
  have hs := sin_le_quintic u hu0.le
  have hg := g_mono |a - 1| (abs_nonneg _) hd1
  rw [← hu] at hg
  have hp := poly_near (a - 1) (by linarith) (by linarith)
  have e1 : ((157 / 50) * |a - 1|) ^ 2 = (157 / 50) ^ 2 * (a - 1) ^ 2 := by rw [mul_pow, sq_abs]
  have e2 : ((157 / 50) * |a - 1|) ^ 4 = (157 / 50) ^ 4 * (a - 1) ^ 4 := by
    rw [mul_pow, show |a - 1| ^ 4 = (|a - 1| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hp' : (3 * a ^ 2 + 1) * (1 - ((157 / 50) * |a - 1|) ^ 2 / 6
      + ((157 / 50) * |a - 1|) ^ 4 / 120) ≤ (1 - (a - 1) ^ 2) * (2 * a * (1 + a)) := by
    rw [e1, e2]; linear_combination hp
  have hsx : Real.sin u ≤ u * (1 - u ^ 2 / 6 + u ^ 4 / 120) := by
    have : u * (1 - u ^ 2 / 6 + u ^ 4 / 120) = u - u ^ 3 / 6 + u ^ 5 / 120 := by ring
    linarith
  have h31 : 0 ≤ 3 * a ^ 2 + 1 := by positivity
  calc (3 * a ^ 2 + 1) * Real.sin u
      ≤ (3 * a ^ 2 + 1) * (u * (1 - ((157 / 50) * |a - 1|) ^ 2 / 6
          + ((157 / 50) * |a - 1|) ^ 4 / 120)) :=
        mul_le_mul_of_nonneg_left (hsx.trans (mul_le_mul_of_nonneg_left hg hu0.le)) h31
    _ = u * ((3 * a ^ 2 + 1) * (1 - ((157 / 50) * |a - 1|) ^ 2 / 6
          + ((157 / 50) * |a - 1|) ^ 4 / 120)) := by ring
    _ ≤ u * ((1 - (a - 1) ^ 2) * (2 * a * (1 + a))) := mul_le_mul_of_nonneg_left hp' hu0.le
    _ = (1 - (a - 1) ^ 2) * (2 * a * (1 + a) * u) := by ring

lemma Bhat_imag_axis_far (y : ℝ) (h1 : 1 / 2 < |y - 1|) (h2 : 1 / 2 < |y + 1|) :
    ‖Bhat (y * Complex.I)‖ ≤ 3 / 4 := by
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0]
    simp only [Complex.ofReal_zero, zero_mul]
    rw [Bhat_zero]
    norm_num
  · have hy1 : y ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
    have hy2 : y ≠ -1 := by intro h; rw [h] at h2; norm_num at h2
    rw [norm_Bhat_imag y h0 hy1 hy2]
    have hy : 0 < |y| := abs_pos.mpr h0
    have hA : |y| < 1 / 2 ∨ 3 / 2 < |y| := by
      rcases lt_abs.mp h1 with h1 | h1 <;> rcases lt_abs.mp h2 with h2 | h2 <;>
        rcases abs_cases y with ⟨hy', _⟩ | ⟨hy', _⟩ <;> rw [hy'] <;>
        first | (left; linarith) | (right; linarith)
    have hk := far_ineq |y| hy hA
    rw [sq_abs] at hk
    have hs : |Real.sin (π * |y|)| = |Real.sin (π * y)| := by
      rcases abs_choice y with h | h <;> rw [h]
      rw [mul_neg, Real.sin_neg, abs_neg]
    rw [hs] at hk
    have hy2' : 0 < |1 - y ^ 2| := abs_pos.mpr (one_sub_sq_ne y hy1 hy2)
    have hden : 0 < 2 * π * |y| * |1 - y ^ 2| := by
      have := Real.pi_pos
      positivity
    rw [div_le_iff₀ hden]
    linarith

lemma Bhat_imag_axis_near (y : ℝ) (h : |y - 1| ≤ 1 / 2) :
    ‖Bhat (y * Complex.I)‖ ≤ 1 - (y - 1) ^ 2 := by
  rcases eq_or_ne y 1 with h1 | h1
  · rw [h1]
    simpa using Bhat_imag_axis_le 1
  · have hab := abs_le.mp h
    have hy : 0 < y := by linarith
    have h0 : y ≠ 0 := hy.ne'
    have h2 : y ≠ -1 := by intro h; linarith
    have hk := near_ineq y h h1
    have hy2 : 0 < |1 - y ^ 2| := abs_pos.mpr (one_sub_sq_ne y h1 h2)
    have hden : 0 < 2 * π * y * |1 - y ^ 2| := by
      have := Real.pi_pos
      positivity
    rw [norm_Bhat_imag y h0 h1 h2, abs_of_pos hy, div_le_iff₀ hden]
    exact hk

lemma derivF (w z : ℂ) : HasDerivAt (fun z : ℂ =>
    cexp (2 * I * z) / 2 * (-I / 2 * (1 + w * z + (w * z) ^ 2 / 2) + (w + w ^ 2 * z) / 4 + I * w ^ 2 / 8)
    + (z + w * z ^ 2 / 2 + w ^ 2 * z ^ 3 / 6) / 2
    - cexp (I * z) / 4 * (-I * (1 + w * z + (w * z) ^ 2 / 2) + (w + w ^ 2 * z) + I * w ^ 2))
    ((cexp (2 * I * z) / 2 + 1 / 2 - cexp (I * z) / 4) * (1 + w * z + (w * z) ^ 2 / 2)) z := by
  have hid : HasDerivAt (fun y : ℂ => y) 1 z := hasDerivAt_id' z
  have e2 : HasDerivAt (fun y : ℂ => cexp (2 * I * y)) (cexp (2 * I * z) * (2 * I * 1)) z :=
    (hid.const_mul (2 * I)).cexp
  have e1 : HasDerivAt (fun y : ℂ => cexp (I * y)) (cexp (I * z) * (I * 1)) z :=
    (hid.const_mul I).cexp
  have q : HasDerivAt (fun y : ℂ => 1 + w * y + (w * y) ^ 2 / 2)
      (0 + w * 1 + (2 * (w * z) ^ 1 * (w * 1)) / 2) z :=
    (((hasDerivAt_const z (1 : ℂ)).add (hid.const_mul w)).add
      (((hid.const_mul w).pow 2).div_const 2))
  have q1 : HasDerivAt (fun y : ℂ => w + w ^ 2 * y) (0 + w ^ 2 * 1) z :=
    (hasDerivAt_const z w).add (hid.const_mul (w ^ 2))
  have q0 : HasDerivAt (fun y : ℂ => y + w * y ^ 2 / 2 + w ^ 2 * y ^ 3 / 6)
      (1 + w * (2 * z ^ 1 * 1) / 2 + w ^ 2 * (3 * z ^ 2 * 1) / 6) z :=
    (hid.add (((hid.pow 2).const_mul w).div_const 2)).add (((hid.pow 3).const_mul (w ^ 2)).div_const 6)
  have A := (((e2.div_const 2).mul ((((q.const_mul (-I / 2)).add (q1.div_const 4)).add
    (hasDerivAt_const z (I * w ^ 2 / 8))))).add (q0.div_const 2)).sub
    ((e1.div_const 4).mul (((q.const_mul (-I)).add q1).add (hasDerivAt_const z (I * w ^ 2))))
  refine A.congr_deriv ?_
  simp only [Pi.add_apply]
  linear_combination ((1 / 2) * cexp (2 * I * z) * (w ^ 2 / 4 - (1 + w * z + (w * z) ^ 2 / 2))
    - (1 / 4) * cexp (I * z) * (w ^ 2 - (1 + w * z + (w * z) ^ 2 / 2))) * I_sq

lemma exp4pi : cexp (2 * I * (2 * (π : ℂ))) = 1 := by
  rw [show 2 * I * (2 * (π : ℂ)) = ((2 : ℕ) : ℂ) * (2 * π * I) by push_cast; ring]
  exact exp_nat_mul_two_pi_mul_I 2

lemma exp2pi : cexp (I * (2 * (π : ℂ))) = 1 := by
  rw [show I * (2 * (π : ℂ)) = 2 * π * I by ring]
  exact exp_two_pi_mul_I

lemma int_gq (w : ℂ) : ∫ s in (0:ℝ)..(2 * π),
    (cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * (1 + w * s + (w * s) ^ 2 / 2)
    = π * (1 + π * w + (8 * (π : ℂ) ^ 2 - 3) / 12 * w ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (derivF w (x : ℂ)).comp_ofReal)]
  · push_cast
    rw [exp4pi, exp2pi]
    simp only [mul_zero, Complex.exp_zero]
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

lemma integrand_eq (w : ℂ) (s : ℝ) :
    ((Real.cos s - 1 / 4 : ℝ) : ℂ) * cexp ((I + w) * (s : ℂ))
    = (cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * cexp (w * s) := by
  have hE : cexp (2 * I * s) = cexp (I * s) ^ 2 := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  have hcos : ((Real.cos s - 1 / 4 : ℝ) : ℂ) = (cexp (I * s) + cexp (-(I * s))) / 2 - 1 / 4 := by
    push_cast; rw [Complex.cos]; ring_nf
  have hneg : cexp (-(I * s)) * cexp (I * s) = 1 := by
    rw [← Complex.exp_add]; simp
  have hsum : cexp ((I + w) * s) = cexp (I * s) * cexp (w * s) := by
    rw [← Complex.exp_add]; ring_nf
  rw [hcos, hE, hsum]
  linear_combination (cexp (w * s) / 2) * hneg

lemma g_norm (s : ℝ) : ‖cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4‖ ≤ 5 / 4 := by
  have h1 : ‖cexp (2 * I * s)‖ = 1 := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (I * s)‖ = 1 := by rw [Complex.norm_exp]; simp
  calc _ ≤ ‖cexp (2 * I * s) / 2 + 1 / 2‖ + ‖cexp (I * s) / 4‖ := norm_sub_le _ _
    _ ≤ ‖cexp (2 * I * s) / 2‖ + ‖(1:ℂ) / 2‖ + ‖cexp (I * s) / 4‖ := by
        gcongr; exact norm_add_le _ _
    _ = 5 / 4 := by rw [norm_div, norm_div, norm_div, h1, h2]; norm_num

lemma exp_rem (u : ℂ) (hu : ‖u‖ ≤ 1) : ‖cexp u - (1 + u + u ^ 2 / 2)‖ ≤ (2 / 9) * ‖u‖ ^ 3 := by
  have h := Complex.exp_bound hu (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℂ) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs] at h
  calc _ ≤ _ := h
    _ = _ := by norm_num [Nat.factorial] <;> ring

lemma Bhat_expand (w : ℂ) (hw : ‖w‖ ≤ 1 / 8) :
    ‖Bhat (I + w) - (1 + π * w + (8 * (π : ℂ) ^ 2 - 3) / 12 * w ^ 2)‖
      ≤ (40 / 9) * π ^ 3 * ‖w‖ ^ 3 := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hB : Bhat (I + w) = 1 / π * ∫ s in (0:ℝ)..(2 * π),
      (cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * cexp (w * s) := by
    unfold Bhat; congr 1; apply intervalIntegral.integral_congr; intro s _; exact integrand_eq w s
  have hP : (1 + π * w + (8 * (π : ℂ) ^ 2 - 3) / 12 * w ^ 2) = 1 / π * ∫ s in (0:ℝ)..(2 * π),
      (cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * (1 + w * s + (w * s) ^ 2 / 2) := by
    rw [int_gq]; field_simp
  have i1 : IntervalIntegrable (fun s : ℝ =>
      (cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * cexp (w * s)) MeasureTheory.volume 0 (2 * π) := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun s : ℝ =>
      (cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * (1 + w * s + (w * s) ^ 2 / 2))
      MeasureTheory.volume 0 (2 * π) := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [hB, hP, ← mul_sub, ← intervalIntegral.integral_sub i1 i2]
  have hbound : ∀ s ∈ Set.uIoc (0:ℝ) (2 * π),
      ‖(cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * cexp (w * s)
        - (cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * (1 + w * s + (w * s) ^ 2 / 2)‖
        ≤ (5 / 4) * ((2 / 9) * (2 * π * ‖w‖) ^ 3) := by
    intro s hs
    rw [Set.uIoc_of_le (by positivity)] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hn : ‖w * (s:ℂ)‖ = ‖w‖ * s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    have hle : ‖w * (s:ℂ)‖ ≤ 2 * π * ‖w‖ := by
      rw [hn]; nlinarith [norm_nonneg w, hs.2]
    have hu : ‖w * (s:ℂ)‖ ≤ 1 := by
      have := Real.pi_lt_d2
      nlinarith [norm_nonneg w]
    rw [← mul_sub, norm_mul]
    have h3 := exp_rem (w * s) hu
    have h4 : (2 / 9) * ‖w * (s:ℂ)‖ ^ 3 ≤ (2 / 9) * (2 * π * ‖w‖) ^ 3 := by gcongr
    exact mul_le_mul (g_norm s) (h3.trans h4) (norm_nonneg _) (by norm_num)
  calc ‖(1:ℂ) / π * ∫ s in (0:ℝ)..(2 * π),
        ((cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * cexp (w * s)
        - (cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * (1 + w * s + (w * s) ^ 2 / 2))‖
      = (1 / π) * ‖∫ s in (0:ℝ)..(2 * π),
        ((cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * cexp (w * s)
        - (cexp (2 * I * s) / 2 + 1 / 2 - cexp (I * s) / 4) * (1 + w * s + (w * s) ^ 2 / 2))‖ := by
        rw [norm_mul]; congr 1
        rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ (1 / π) * ((5 / 4) * ((2 / 9) * (2 * π * ‖w‖) ^ 3) * |2 * π - 0|) := by
        gcongr; exact intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (40 / 9) * π ^ 3 * ‖w‖ ^ 3 := by
        rw [sub_zero, abs_of_pos (by positivity)]; field_simp; ring

lemma Q_ineq (p c α a b d : ℝ) (hp1 : 3.14 < p) (hp2 : p < 3.15) (hc : 12 * c = 8 * p ^ 2 - 3)
    (hα : 12 * p * α = 2 * p ^ 2 - 3) (ha : 0 ≤ a) (hd : d = a + α * b ^ 2) (hd0 : d ≤ 1 / 1000) :
    (1 - p * a + c * (a ^ 2 - b ^ 2)) ^ 2 + (p * b - 2 * c * a * b) ^ 2
      ≤ (1 - (p + 1) * d / 2) ^ 2 := by
  have hc7 : c ≤ 7 := by nlinarith
  have hc0 : 0 ≤ c := by nlinarith
  have hα3 : 1 / 3 ≤ α := by nlinarith
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hαb : 0 ≤ α * b ^ 2 := by positivity
  have had : a ≤ d := by linarith
  have hbd : b ^ 2 ≤ 3 * d := by nlinarith
  have hd0' : 0 ≤ d := by linarith
  have ha2 : a ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ ha had 2
  have hca2 : c * a ^ 2 ≤ 7 * d ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hc7 (sq_nonneg a)]
  have hcb2 : c * b ^ 2 ≤ 21 * d := by nlinarith [mul_le_mul hc7 hbd hb2 (by norm_num)]
  have hpa : p * a ≤ 4 * d := by nlinarith
  have hd2 : d ^ 2 ≤ d / 1000 := by nlinarith
  have hca0 : 0 ≤ c * a ^ 2 := by positivity
  have hcb0 : 0 ≤ c * b ^ 2 := by positivity
  have hpa0 : 0 ≤ p * a := by nlinarith
  have hX : |-p * a + c * (a ^ 2 - b ^ 2)| ≤ 32 * d := by
    rw [abs_le]; constructor <;> nlinarith
  have hX2 : (-p * a + c * (a ^ 2 - b ^ 2)) ^ 2 ≤ (32 * d) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  have h4 : (c * a ^ 2) * (c * b ^ 2) ≤ (7 * d ^ 2) * (21 * d) :=
    mul_le_mul hca2 hcb2 hcb0 (by positivity)
  have h5 : 0 ≤ p * c * a * b ^ 2 := by
    have : 0 ≤ p := by linarith
    positivity
  have key : (1 - p * a + c * (a ^ 2 - b ^ 2)) ^ 2 + (p * b - 2 * c * a * b) ^ 2
      = 1 - 2 * p * d + (2 * c * a ^ 2 + (-p * a + c * (a ^ 2 - b ^ 2)) ^ 2
        - 4 * (p * c * a * b ^ 2) + 4 * ((c * a ^ 2) * (c * b ^ 2))) := by
    rw [hd]; linear_combination (-b ^ 2 / 6) * hc + (b ^ 2 / 6) * hα
  rw [key]
  have h6 : 0 ≤ (p - 3) * d := mul_nonneg (by linarith) hd0'
  nlinarith [sq_nonneg ((p + 1) * d)]

lemma P_re (p r : ℝ) (w : ℂ) : ((1:ℂ) + (p:ℂ) * w + (r:ℂ) * w ^ 2).re
    = 1 - p * (-w.re) + r * ((-w.re) ^ 2 - w.im ^ 2) := by
  simp [pow_two]

lemma P_im (p r : ℝ) (w : ℂ) : ((1:ℂ) + (p:ℂ) * w + (r:ℂ) * w ^ 2).im
    = p * w.im - 2 * r * (-w.re) * w.im := by
  simp [pow_two]; ring

lemma Bhat_local : ∃ d0 : ℝ, 0 < d0 ∧ ∀ z : ℂ, z.re ≤ 0 → pd z Complex.I ≤ d0 →
    ‖Bhat z‖ ≤ 1 - pd z Complex.I := by
  refine ⟨1 / 10 ^ 7, by norm_num, ?_⟩
  intro z hz hd
  obtain ⟨w, rfl⟩ : ∃ w, z = I + w := ⟨z - I, by ring⟩
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have hwre : w.re ≤ 0 := by simpa using hz
  have ha : 0 ≤ -w.re := by linarith
  have hpd : pd (I + w) I = -w.re + (2 * π ^ 2 - 3) / (12 * π) * w.im ^ 2 := by
    unfold pd; rw [show I + w - I = w by ring, abs_of_nonpos hwre, sq_abs]
  generalize hdg : pd (I + w) I = d at hd hpd ⊢
  have hα : 12 * π * ((2 * π ^ 2 - 3) / (12 * π)) = 2 * π ^ 2 - 3 := by field_simp
  have hc : 12 * ((8 * π ^ 2 - 3) / 12) = 8 * π ^ 2 - 3 := by ring
  have hd7 : d ≤ 1 / 1000 := by linarith [show (1:ℝ) / 10 ^ 7 ≤ 1 / 1000 by norm_num]
  have hQ := Q_ineq π ((8 * π ^ 2 - 3) / 12) ((2 * π ^ 2 - 3) / (12 * π)) (-w.re) w.im
    d hp1 hp2 hc hα ha hpd hd7
  have hα3 : 1 / 3 ≤ (2 * π ^ 2 - 3) / (12 * π) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hb0 : 0 ≤ w.im ^ 2 := sq_nonneg _
  have hab : 0 ≤ (2 * π ^ 2 - 3) / (12 * π) * w.im ^ 2 := by positivity
  have hb : w.im ^ 2 ≤ 3 * d := by nlinarith
  have hd0 : 0 ≤ d := by linarith
  have had : -w.re ≤ d := by linarith
  have hw2 : ‖w‖ ^ 2 = (-w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre2 : (-w.re) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ ha had 2
  have hdd : d ^ 2 ≤ d := by nlinarith
  have h5 : ‖w‖ ^ 2 ≤ 4 * d := by linarith
  have hw1 : ‖w‖ ≤ 1 / 1000 := by
    have h7 : ‖w‖ ^ 2 ≤ (1 / 1000) ^ 2 := by
      have : d ≤ 1 / 10 ^ 7 := hd
      norm_num at this ⊢; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp h7
  have hE := Bhat_expand w (by linarith)
  have hcP : (8 * (π : ℂ) ^ 2 - 3) / 12 = (((8 * π ^ 2 - 3) / 12 : ℝ) : ℂ) := by push_cast; ring
  rw [hcP] at hE
  have hPn : ‖(1 : ℂ) + (π : ℂ) * w + (((8 * π ^ 2 - 3) / 12 : ℝ) : ℂ) * w ^ 2‖ ^ 2
      = (1 - π * (-w.re) + (8 * π ^ 2 - 3) / 12 * ((-w.re) ^ 2 - w.im ^ 2)) ^ 2
      + (π * w.im - 2 * ((8 * π ^ 2 - 3) / 12) * (-w.re) * w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, P_re, P_im]; ring
  generalize hPg : (1 : ℂ) + (π : ℂ) * w + (((8 * π ^ 2 - 3) / 12 : ℝ) : ℂ) * w ^ 2 = P at hE hPn
  have hT5 : (π + 1) * d ≤ 5 * d := mul_le_mul_of_nonneg_right (by linarith) hd0
  have hT : 0 ≤ 1 - (π + 1) * d / 2 := by linarith
  have hsq : ‖P‖ ^ 2 ≤ (1 - (π + 1) * d / 2) ^ 2 := by rw [hPn]; exact hQ
  have hPT : ‖P‖ ≤ 1 - (π + 1) * d / 2 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hT (by norm_num)).mp hsq
  have h3 : π ^ 3 ≤ 32 := by
    have : π ^ 3 ≤ 3.15 ^ 3 := pow_le_pow_left₀ hp0.le hp2.le 3
    norm_num at this ⊢; linarith
  have h4 : ‖w‖ ^ 3 ≤ ‖w‖ ^ 2 * (1 / 1000) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
  have hpd3 : 0 ≤ (π - 3) * d := mul_nonneg (by linarith) hd0
  have hE2 : (40 / 9) * π ^ 3 * ‖w‖ ^ 3 ≤ (π - 1) * d / 2 := by
    calc (40 / 9) * π ^ 3 * ‖w‖ ^ 3 ≤ (40 / 9) * 32 * (‖w‖ ^ 2 * (1 / 1000)) := by gcongr
      _ ≤ (40 / 9) * 32 * (4 * d * (1 / 1000)) := by gcongr
      _ ≤ (π - 1) * d / 2 := by nlinarith
  have := norm_sub_norm_le (Bhat (I + w)) P
  linarith


lemma Bhat_le_one (z : ℂ) (hz : z.re ≤ 0) : ‖Bhat z‖ ≤ 1 := by
  obtain ⟨R0, hR0, hdec⟩ := Bhat_decay
  have him : ∀ w : ℂ, w.re = 0 → ‖Bhat w‖ ≤ 1 := by
    intro w hw
    have : w = (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    rw [this]; exact Bhat_imag_axis_le _
  rcases eq_or_lt_of_le hz with h0 | hneg
  · exact him z h0
  by_cases hR : R0 ≤ ‖z‖
  · exact (hdec z hz hR).trans (by norm_num)
  push Not at hR
  set U : Set ℂ := {w | w.re < 0} ∩ Metric.ball 0 R0 with hU
  have hUo : IsOpen U :=
    (isOpen_lt Complex.continuous_re continuous_const).inter Metric.isOpen_ball
  have hcl : closure U ⊆ {w | w.re ≤ 0} ∩ Metric.closedBall 0 R0 := by
    apply closure_minimal
    · intro w hw
      exact ⟨show w.re ≤ 0 from le_of_lt hw.1, Metric.ball_subset_closedBall hw.2⟩
    · exact (isClosed_le Complex.continuous_re continuous_const).inter Metric.isClosed_closedBall
  have hzU : z ∈ U := ⟨hneg, by simpa using hR⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball.subset Set.inter_subset_right)
    (Bhat_differentiable.diffContOnCl) ?_ (subset_closure hzU)
  intro w hw
  rw [hUo.frontier_eq] at hw
  obtain ⟨hwc, hwU⟩ := hw
  obtain ⟨hw1, hw2⟩ := hcl hwc
  simp only [Set.mem_ofPred_eq] at hw1
  by_cases hre : w.re = 0
  · exact him w hre
  · have hlt : w.re < 0 := lt_of_le_of_ne hw1 hre
    have : R0 ≤ ‖w‖ := by
      by_contra hc
      push Not at hc
      exact hwU ⟨hlt, by simpa using hc⟩
    exact (hdec w hw1 this).trans (by norm_num)

lemma Bhat_lt_one (z : ℂ) (hz : z.re ≤ 0) (h1 : z ≠ Complex.I) (h2 : z ≠ -Complex.I) :
    ‖Bhat z‖ < 1 := by
  rcases eq_or_lt_of_le hz with h0 | hneg
  · have hz' : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [h0]
    rw [hz']
    apply Bhat_imag_axis_lt
    · intro h; apply h1; rw [hz', h]; simp
    · intro h; apply h2; rw [hz', h]; simp
  rcases lt_or_eq_of_le (Bhat_le_one z hz) with h | h
  · exact h
  exfalso
  obtain ⟨R0, hR0, hdec⟩ := Bhat_decay
  set H : Set ℂ := {w | w.re < 0} with hH
  have hHo : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hHc : IsPreconnected H := (convex_halfSpace_re_lt 0).isPreconnected
  have hmax : IsMaxOn (norm ∘ Bhat) H z := by
    intro w hw
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    rw [h]; exact Bhat_le_one w (le_of_lt hw)
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hHc hHo
    Bhat_differentiable.differentiableOn hneg hmax
  have hw : ((-R0 : ℝ) : ℂ) ∈ H := by
    show (((-R0 : ℝ) : ℂ)).re < 0
    simp; linarith
  have h3 := heq hw
  simp only [Function.const_apply] at h3
  have h4 := hdec ((-R0 : ℝ) : ℂ) (by simp; linarith) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)])
  rw [h3, h] at h4
  norm_num at h4

lemma pd_conj (z : ℂ) : pd (starRingEnd ℂ z) Complex.I = pd z (-Complex.I) := by
  unfold pd
  have e1 : |(starRingEnd ℂ z - Complex.I).im| = |(z - -Complex.I).im| := by
    rw [← abs_neg]; congr 1; simp; ring
  rw [e1]; simp

theorem Bhat_key : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z : ℂ, z.re ≤ 0 →
    ‖Bhat z‖ ≤ max (1 - min (pd z Complex.I) (pd z (-Complex.I))) (1 - δ) := by
  obtain ⟨R0, hR0, hdec⟩ := Bhat_decay
  obtain ⟨d0, hd0, hloc⟩ := Bhat_local
  have hpdc : ∀ c : ℂ, Continuous (fun z => pd z c) := by
    intro c; unfold pd; fun_prop
  set K : Set ℂ := {w | w.re ≤ 0} ∩ Metric.closedBall 0 R0 ∩
    {w | d0 ≤ pd w Complex.I} ∩ {w | d0 ≤ pd w (-Complex.I)} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (((isClosed_le Complex.continuous_re continuous_const).inter
        Metric.isClosed_closedBall).inter (isClosed_le continuous_const (hpdc _))).inter
        (isClosed_le continuous_const (hpdc _))
    · exact Metric.isBounded_closedBall.subset (fun w hw => hw.1.1.2)
  have hpdI : pd Complex.I Complex.I = 0 := by simp [pd]
  have hpdI' : pd (-Complex.I) (-Complex.I) = 0 := by simp [pd]
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, M < 1 ∧ ∀ w ∈ K, ‖Bhat w‖ ≤ M := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨0, by norm_num, by simp [he]⟩
    obtain ⟨w0, hw0, hmax⟩ := hKc.exists_isMaxOn hne
      (Bhat_differentiable.continuous.norm.continuousOn)
    refine ⟨‖Bhat w0‖, ?_, fun w hw => hmax hw⟩
    apply Bhat_lt_one w0 hw0.1.1.1
    · intro h; have : d0 ≤ pd w0 Complex.I := hw0.1.2; rw [h, hpdI] at this; linarith
    · intro h; have : d0 ≤ pd w0 (-Complex.I) := hw0.2; rw [h, hpdI'] at this; linarith
  refine ⟨min (1 - M) (1 / 4), lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro z hz
  by_cases hA : pd z Complex.I ≤ d0
  · apply le_max_of_le_left
    exact (hloc z hz hA).trans (by linarith [min_le_left (pd z Complex.I) (pd z (-Complex.I))])
  by_cases hB : pd z (-Complex.I) ≤ d0
  · apply le_max_of_le_left
    have hc : (starRingEnd ℂ z).re ≤ 0 := by simpa using hz
    have := hloc (starRingEnd ℂ z) hc (by rw [pd_conj]; exact hB)
    rw [Bhat_conj, Complex.norm_conj, pd_conj] at this
    exact this.trans (by linarith [min_le_right (pd z Complex.I) (pd z (-Complex.I))])
  push Not at hA hB
  apply le_max_of_le_right
  by_cases hR : ‖z‖ ≤ R0
  · have hzK : z ∈ K := ⟨⟨⟨hz, by simpa using hR⟩, le_of_lt hA⟩, le_of_lt hB⟩
    exact (hM z hzK).trans (by linarith [min_le_left (1 - M) (1 / 4)])
  · push Not at hR
    exact (hdec z hz (le_of_lt hR)).trans (by linarith [min_le_right (1 - M) (1 / 4)])
lemma exp_two_pi_mul (k : ℤ) : Complex.exp ((k : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
  rw [show ((k : ℂ) * I * ((2 * π : ℝ) : ℂ)) = (k : ℂ) * (2 * π * I) by push_cast; ring]
  exact exp_int_mul_two_pi_mul_I k

lemma Bhat_I : Bhat Complex.I = 1 := by
  unfold Bhat
  have hpt : ∀ s : ℝ, ((Real.cos s - 1 / 4 : ℝ) : ℂ) * Complex.exp (I * (s : ℂ)) =
      (1 / 2 : ℂ) * Complex.exp (((2 : ℤ) : ℂ) * I * (s : ℂ)) + 1 / 2
        - (1 / 4 : ℂ) * Complex.exp (((1 : ℤ) : ℂ) * I * (s : ℂ)) := by
    intro s
    have h1 : Complex.exp (2 * I * s) = Complex.exp (I * s) * Complex.exp (I * s) := by
      rw [← Complex.exp_add]; ring_nf
    have h4 : Complex.exp (1 * I * s) = Complex.exp (I * s) := by rw [one_mul]
    have h2 : Complex.exp (-s * I) * Complex.exp (I * s) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    have h3 : Complex.exp (s * I) = Complex.exp (I * s) := by ring_nf
    push_cast
    rw [Complex.cos, h1, h3, h4]
    linear_combination (1 / 2 : ℂ) * h2
  simp_rw [hpt]
  have hc : ∀ k : ℤ, k ≠ 0 →
      ∫ s in (0:ℝ)..(2 * π), Complex.exp (((k : ℂ) * I) * (s : ℂ)) = 0 := by
    intro k hk
    rw [integral_exp_mul_complex]
    · rw [exp_two_pi_mul]; simp
    · simp [hk, Complex.I_ne_zero]
  have hi : ∀ k : ℤ, IntervalIntegrable (fun s : ℝ => Complex.exp (((k : ℂ) * I) * (s : ℂ)))
      MeasureTheory.volume 0 (2 * π) := by
    intro k
    exact (by fun_prop : Continuous fun s : ℝ => Complex.exp (((k : ℂ) * I) * (s : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hc 2 (by norm_num), hc 1 (by norm_num)]
  · simp
    field_simp
  · exact (hi 2).const_mul _
  · exact intervalIntegrable_const
  · exact ((hi 2).const_mul _).add intervalIntegrable_const
  · exact (hi 1).const_mul _



end WH

namespace OMA.S_arxiv_2407_06929

open scoped ENNReal Real


lemma filter_eq (ω : ℝ) (hω : 0 < ω) (c : ℂ) :
    (((2 : ℝ) / (2 * π / ω) : ℝ) : ℂ) *
      ∫ t in (0:ℝ)..(2 * π / ω), ((Real.cos (ω * t) - 1 / 4 : ℝ) : ℂ) * Complex.exp (c * (t : ℂ))
      = WH.Bhat (c / ω) := by
  have hω0 : ω ≠ 0 := hω.ne'
  have key : ∫ t in (0:ℝ)..(2 * π / ω), ((Real.cos (ω * t) - 1 / 4 : ℝ) : ℂ) * Complex.exp (c * (t : ℂ))
      = ∫ t in (0:ℝ)..(2 * π / ω), (fun s : ℝ => ((Real.cos s - 1 / 4 : ℝ) : ℂ) *
          Complex.exp (c / ω * (s : ℂ))) (ω * t) := by
    congr 1; funext t
    simp only []
    congr 2
    have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω0
    push_cast
    field_simp
  rw [key, intervalIntegral.integral_comp_mul_left (fun s : ℝ => ((Real.cos s - 1 / 4 : ℝ) : ℂ) *
          Complex.exp (c / ω * (s : ℂ))) hω0, mul_zero,
    show ω * (2 * π / ω) = 2 * π by field_simp]
  unfold WH.Bhat
  rw [Complex.real_smul, ← mul_assoc]
  congr 1
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma norm_mono (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (f g : Fin m → ℂ) (h : ∀ j, ‖f j‖ ≤ ‖g j‖) :
    ‖WithLp.toLp p f‖ ≤ ‖WithLp.toLp p g‖ := by
  by_cases hp : p = ∞
  · subst hp
    rw [PiLp.norm_toLp, PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (h j).trans (norm_le_pi_norm g j)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    rw [PiLp.norm_eq_sum hp', PiLp.norm_eq_sum hp']
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => by positivity)
      (Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (norm_nonneg _) (h j) hp'.le)
      (by positivity)

lemma norm_scale (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (x μ : Fin m → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ j, ‖μ j‖ ≤ r) :
    ‖WithLp.toLp p (fun j => μ j * x j)‖ ≤ r * ‖WithLp.toLp p x‖ := by
  have hle : ∀ j, ‖(fun j => μ j * x j) j‖ ≤ ‖(fun j => (r : ℂ) * x j) j‖ := by
    intro j; simp only [norm_mul]; rw [Complex.norm_real, Real.norm_of_nonneg hr]
    gcongr; exact h j
  have hrx : ‖WithLp.toLp p (fun j => (r:ℂ) * x j)‖ = r * ‖WithLp.toLp p x‖ := by
    have : WithLp.toLp p (fun j => (r:ℂ) * x j) = (r:ℂ) • WithLp.toLp p x := by
      ext j; simp
    rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [← hrx]
  exact norm_mono p _ _ hle

lemma opNorm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin m → ℂ) :
    ‖WithLp.toLp p (M.mulVec v)‖ ≤ opNorm p M * ‖WithLp.toLp p v‖ := by
  have := (LinearMap.toContinuousLinearMap ((WithLp.linearEquiv p ℂ (Fin m → ℂ)).symm.toLinearMap
    ∘ₗ Matrix.toLin' M ∘ₗ (WithLp.linearEquiv p ℂ (Fin m → ℂ)).toLinearMap)).le_opNorm
    (WithLp.toLp p v)
  simpa [opNorm] using this

lemma hasDerivAt_cexp_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (a * (t : ℂ))) (a * Complex.exp (a * (t : ℂ))) t := by
  have h : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a t := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul a).comp_ofReal
  have := h.cexp
  rwa [mul_comm] at this

open Matrix in
lemma step {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) (Λ F : Fin m → ℂ) (ω : ℝ) (hω : 0 < ω)
    (hR : IsUnit R) (wstar : Fin m → ℂ)
    (hw : (Complex.I * (ω : ℂ)) • wstar = (R * Matrix.diagonal Λ * R⁻¹).mulVec wstar - F)
    (W : ℝ → Fin m → ℂ) (w0 w1 : Fin m → ℂ) (h0 : W 0 = w0)
    (hW : ∀ t, HasDerivAt W ((R * Matrix.diagonal Λ * R⁻¹).mulVec (W t) -
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • F) t)
    (h1 : w1 = ((2 : ℝ) / (2 * π / ω) : ℝ) •
      ∫ t in (0 : ℝ)..(2 * π / ω), (Real.cos (ω * t) - 1 / 4 : ℝ) • W t) :
    R⁻¹.mulVec (w1 - wstar) = fun j => WH.Bhat (Λ j / ω) * (R⁻¹.mulVec (w0 - wstar)) j := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdet
  set A := R * Matrix.diagonal Λ * R⁻¹ with hA
  have hRA : R⁻¹ * A = Matrix.diagonal Λ * R⁻¹ := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hmv : ∀ v, R⁻¹ *ᵥ (A *ᵥ v) = Matrix.diagonal Λ *ᵥ (R⁻¹ *ᵥ v) := by
    intro v; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRA]
  set y := R⁻¹ *ᵥ wstar with hy
  have hF : ∀ j, (R⁻¹ *ᵥ F) j = (Λ j - Complex.I * ω) * y j := by
    intro j
    have : F = A *ᵥ wstar - (Complex.I * ω) • wstar := by rw [hw]; abel
    rw [this, Matrix.mulVec_sub, hmv, Matrix.mulVec_smul, Pi.sub_apply, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul]
    ring
  let L : Fin m → (Fin m → ℂ) →L[ℂ] ℂ := fun j =>
    (ContinuousLinearMap.proj j).comp (LinearMap.toContinuousLinearMap (Matrix.toLin' R⁻¹))
  have hL : ∀ j v, L j v = (R⁻¹ *ᵥ v) j := by
    intro j v; simp [L]
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  funext j
  set u : ℝ → ℂ := fun t => (R⁻¹ *ᵥ W t) j with hu_def
  have hu : ∀ t, HasDerivAt u (Λ j * u t -
      Complex.exp (Complex.I * ω * t) * ((Λ j - Complex.I * ω) * y j)) t := by
    intro t
    have := ((L j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hW t)
    simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', hL] at this
    refine this.congr_deriv ?_
    rw [Matrix.mulVec_sub, hmv, Matrix.mulVec_smul, Pi.sub_apply, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul, hF]
  have hk : ∀ t, HasDerivAt (fun t : ℝ => Complex.exp (-Λ j * t) *
      (u t - Complex.exp (Complex.I * ω * t) * y j)) 0 t := by
    intro t
    have := (hasDerivAt_cexp_mul (-Λ j) t).mul
      ((hu t).sub ((hasDerivAt_cexp_mul (Complex.I * ω) t).mul_const (y j)))
    exact this.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hconst : ∀ t : ℝ, Complex.exp (-Λ j * t) * (u t - Complex.exp (Complex.I * ω * t) * y j)
      = u 0 - y j := by
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hk t).differentiableAt)
      (fun t => (hk t).deriv) t 0
    rw [this]; simp
  set a := (R⁻¹ *ᵥ (w0 - wstar)) j with ha_def
  have ha : a = u 0 - y j := by
    rw [ha_def, Matrix.mulVec_sub, Pi.sub_apply, ← h0]
  have hsol : ∀ t, u t = Complex.exp (Λ j * t) * a + Complex.exp (Complex.I * ω * t) * y j := by
    intro t
    have hc := hconst t
    rw [← ha] at hc
    have he : Complex.exp (Λ j * t) * Complex.exp (-Λ j * t) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    linear_combination (-(u t - Complex.exp (Complex.I * ω * t) * y j)) * he
      + Complex.exp (Λ j * t) * hc
  have hint : IntervalIntegrable (fun t => (Real.cos (ω * t) - 1 / 4 : ℝ) • W t)
      MeasureTheory.volume 0 (2 * π / ω) :=
    (by fun_prop : Continuous fun t => (Real.cos (ω * t) - 1 / 4 : ℝ) • W t).intervalIntegrable _ _
  have hcomp : (R⁻¹ *ᵥ w1) j = ((2 : ℝ) / (2 * π / ω) : ℝ) •
      ∫ t in (0 : ℝ)..(2 * π / ω), ((Real.cos (ω * t) - 1 / 4 : ℝ) : ℂ) * u t := by
    rw [← hL, h1, ContinuousLinearMap.map_smul_of_tower,
      ← (L j).intervalIntegral_comp_comm hint]
    simp only [hL, Matrix.mulVec_smul, Pi.smul_apply, Complex.real_smul, hu_def]
  have hpt : ∀ t : ℝ, ((Real.cos (ω * t) - 1 / 4 : ℝ) : ℂ) * u t =
      ((Real.cos (ω * t) - 1 / 4 : ℝ) : ℂ) * Complex.exp (Λ j * t) * a +
      ((Real.cos (ω * t) - 1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * ω * t) * y j := by
    intro t; rw [hsol t]; ring
  have hci : ∀ c : ℂ, IntervalIntegrable
      (fun t : ℝ => ((Real.cos (ω * t) - 1 / 4 : ℝ) : ℂ) * Complex.exp (c * t))
      MeasureTheory.volume 0 (2 * π / ω) := fun c =>
    (by fun_prop : Continuous fun t : ℝ =>
      ((Real.cos (ω * t) - 1 / 4 : ℝ) : ℂ) * Complex.exp (c * t)).intervalIntegrable _ _
  simp_rw [hpt] at hcomp
  rw [intervalIntegral.integral_add ((hci _).mul_const _) ((hci _).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    Complex.real_smul, mul_add, ← mul_assoc, ← mul_assoc, filter_eq ω hω, filter_eq ω hω,
    show Complex.I * (ω : ℂ) / ω = Complex.I by
      field_simp [show (ω : ℂ) ≠ 0 by exact_mod_cast hω.ne'], WH.Bhat_I, one_mul] at hcomp
  rw [Matrix.mulVec_sub, Pi.sub_apply, hcomp]
  ring

lemma pd_pos {z w : ℂ} (h : z ≠ w) : 0 < pd z w := by
  unfold pd
  have hα : 0 < (2 * Real.pi ^ 2 - 3) / (12 * Real.pi) :=
    div_pos (by nlinarith [Real.pi_gt_three]) (by positivity)
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr h
  by_cases hre : (z - w).re = 0
  · have him : (z - w).im ≠ 0 := fun him => hzw (Complex.ext (by simpa using hre) (by simpa using him))
    have h2 : 0 < |(z - w).im| ^ 2 := by positivity
    have := mul_pos hα h2
    linarith [abs_nonneg (z - w).re]
  · have h1 : 0 < |(z - w).re| := abs_pos.mpr hre
    have := mul_nonneg hα.le (sq_nonneg |(z - w).im|)
    linarith

theorem wh_main : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ (m : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) (Λ : Fin m → ℂ) (F : Fin m → ℂ) (ω : ℝ),
      0 < ω → IsUnit R →
      (∀ j, (Λ j).re ≤ 0) →
      (∀ j, Λ j ≠ Complex.I * (ω : ℂ) ∧ Λ j ≠ -(Complex.I * (ω : ℂ))) →
      ∀ (wstar : Fin m → ℂ),
        (Complex.I * (ω : ℂ)) • wstar = (R * Matrix.diagonal Λ * R⁻¹).mulVec wstar - F →
      ∀ (W : ℕ → ℝ → Fin m → ℂ) (what : ℕ → Fin m → ℂ),
        (∀ n, W n 0 = what n) →
        (∀ n t, HasDerivAt (W n)
          ((R * Matrix.diagonal Λ * R⁻¹).mulVec (W n t) - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • F) t) →
        (∀ n, what (n + 1) = ((2 : ℝ) / (2 * π / ω) : ℝ) •
          ∫ t in (0 : ℝ)..(2 * π / ω), (Real.cos (ω * t) - 1 / 4 : ℝ) • W n t) →
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧
          r ≤ max (1 - ⨅ j, min (pd (Λ j / ω) Complex.I) (pd (Λ j / ω) (-Complex.I)))
            (1 - δ) ∧
          Filter.Tendsto what Filter.atTop (nhds wstar) ∧
          ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
            (∀ n, ‖WithLp.toLp p (R⁻¹.mulVec (what (n + 1) - wstar))‖ ≤
              r * ‖WithLp.toLp p (R⁻¹.mulVec (what n - wstar))‖) ∧
            (∀ n, ‖WithLp.toLp p (what n - wstar)‖ ≤
              opNorm p R * opNorm p R⁻¹ * r ^ n * ‖WithLp.toLp p (what 0 - wstar)‖) := by
  obtain ⟨δ, hδ0, hδ1, hB⟩ := WH.Bhat_key
  have hpd : ∀ a b, WH.pd a b = pd a b := fun a b => rfl
  simp only [hpd] at hB
  refine ⟨δ, hδ0, hδ1, ?_⟩
  intro m R Λ F ω hω hR hre hne wstar hw W what hW0 hW hwhat
  have hstep : ∀ n, R⁻¹.mulVec (what (n + 1) - wstar) =
      fun j => WH.Bhat (Λ j / ω) * (R⁻¹.mulVec (what n - wstar)) j :=
    fun n => step R Λ F ω hω hR wstar hw (W n) (what n) (what (n + 1)) (hW0 n) (hW n) (hwhat n)
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hre' : ∀ j, (Λ j / ω).re ≤ 0 := fun j => by
    rw [Complex.div_ofReal_re]; exact div_nonpos_of_nonpos_of_nonneg (hre j) hω.le
  set ε := ⨅ j, min (pd (Λ j / ω) Complex.I) (pd (Λ j / ω) (-Complex.I)) with hε
  obtain ⟨r, hr0, hr1, hrle, hμ⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ≤ max (1 - ε) (1 - δ) ∧
      ∀ j, ‖WH.Bhat (Λ j / ω)‖ ≤ r := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1 - δ, by linarith, by linarith, le_max_right _ _, fun j => isEmptyElim j⟩
    · have hpos : ∀ j, 0 < min (pd (Λ j / ω) Complex.I) (pd (Λ j / ω) (-Complex.I)) := by
        intro j
        have hz1 : Λ j / ω ≠ Complex.I := fun h => (hne j).1 (by rw [div_eq_iff hωc] at h; rw [h])
        have hz2 : Λ j / ω ≠ -Complex.I := fun h => (hne j).2 (by
          rw [div_eq_iff hωc] at h; rw [h]; ring)
        exact lt_min (pd_pos hz1) (pd_pos hz2)
      have hεpos : 0 < ε := by
        obtain ⟨j0, hj0⟩ := exists_eq_ciInf_of_finite
          (f := fun j => min (pd (Λ j / ω) Complex.I) (pd (Λ j / ω) (-Complex.I)))
        rw [hε, ← hj0]; exact hpos j0
      refine ⟨max (1 - ε) (1 - δ), lt_max_of_lt_right (by linarith),
        max_lt (by linarith) (by linarith), le_rfl, fun j => ?_⟩
      refine (hB _ (hre' j)).trans (max_le_max ?_ le_rfl)
      have := ciInf_le (Set.finite_range
        (fun j => min (pd (Λ j / ω) Complex.I) (pd (Λ j / ω) (-Complex.I)))).bddBelow j
      rw [← hε] at this
      linarith
  have h19 : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ),
      ‖WithLp.toLp p (R⁻¹.mulVec (what (n + 1) - wstar))‖ ≤
        r * ‖WithLp.toLp p (R⁻¹.mulVec (what n - wstar))‖ := by
    intro p _ n
    rw [hstep n]
    exact norm_scale p _ _ r hr0.le hμ
  have hiter : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ),
      ‖WithLp.toLp p (R⁻¹.mulVec (what n - wstar))‖ ≤
        r ^ n * ‖WithLp.toLp p (R⁻¹.mulVec (what 0 - wstar))‖ := by
    intro p _ n
    induction n with
    | zero => simp
    | succ k ih =>
      calc _ ≤ r * ‖WithLp.toLp p (R⁻¹.mulVec (what k - wstar))‖ := h19 p k
        _ ≤ r * (r ^ k * ‖WithLp.toLp p (R⁻¹.mulVec (what 0 - wstar))‖) :=
          mul_le_mul_of_nonneg_left ih hr0.le
        _ = _ := by ring
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
  have h20 : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ),
      ‖WithLp.toLp p (what n - wstar)‖ ≤
        opNorm p R * opNorm p R⁻¹ * r ^ n * ‖WithLp.toLp p (what 0 - wstar)‖ := by
    intro p _ n
    have e1 : what n - wstar = R.mulVec (R⁻¹.mulVec (what n - wstar)) := by
      rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
    have hn1 : 0 ≤ opNorm p R := norm_nonneg _
    have hn2 : 0 ≤ r ^ n := pow_nonneg hr0.le n
    calc ‖WithLp.toLp p (what n - wstar)‖
        = ‖WithLp.toLp p (R.mulVec (R⁻¹.mulVec (what n - wstar)))‖ := by rw [← e1]
      _ ≤ opNorm p R * ‖WithLp.toLp p (R⁻¹.mulVec (what n - wstar))‖ := opNorm_le p R _
      _ ≤ opNorm p R * (r ^ n * ‖WithLp.toLp p (R⁻¹.mulVec (what 0 - wstar))‖) :=
          mul_le_mul_of_nonneg_left (hiter p n) hn1
      _ ≤ opNorm p R * (r ^ n * (opNorm p R⁻¹ * ‖WithLp.toLp p (what 0 - wstar)‖)) := by
          gcongr; exact opNorm_le p R⁻¹ _
      _ = _ := by ring
  have hlim : Filter.Tendsto what Filter.atTop (nhds wstar) := by
    set C := opNorm ∞ R * opNorm ∞ R⁻¹ * ‖what 0 - wstar‖ with hC
    have hl : Filter.Tendsto (fun n : ℕ => C * r ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hl
    have := h20 ∞ n
    simp only [PiLp.norm_toLp] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hC]; ring
  exact ⟨r, hr0, hr1, hrle, hlim, fun p _ => ⟨h19 p, h20 p⟩⟩

end OMA.S_arxiv_2407_06929


theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06929.main := OMA.S_arxiv_2407_06929.wh_main