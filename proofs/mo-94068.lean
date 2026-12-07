import OMAStatements.S_mo_94068
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Mo94068

noncomputable section

section Euler

open Set Filter MeasureTheory
open scoped Topology Interval Asymptotics


noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N - 1), (((n+1 : ℕ) : ℂ) ^ (-s))) +
    (N : ℂ) ^ (1-s) / (s-1) + (N : ℂ) ^ (-s)/2 + s*(N : ℂ)^(-s-1)/12

private noncomputable def emB1 (u : ℝ) : ℝ := u - 1 / 2
private noncomputable def emB2 (u : ℝ) : ℝ := u ^ 2 - u + 1 / 6
private noncomputable def emB3 (u : ℝ) : ℝ := u * (u - 1 / 2) * (u - 1)

private lemma emB3_abs_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |emB3 u| ≤ 1 / 20 := by
  let a : ℝ := |u - 1 / 2|
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha1 : a ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : (u - 1 / 2)^2 ≤ 1 / 4 := by
    rw [← sq_abs]
    change a^2 ≤ 1 / 4
    calc
      a^2 ≤ (1 / 2 : ℝ)^2 := (sq_le_sq₀ ha0 (by norm_num)).2 ha1
      _ = _ := by norm_num
  have heq : |emB3 u| = a * (1 / 4 - a^2) := by
    rw [show emB3 u = (u - 1 / 2) * ((u - 1 / 2)^2 - 1 / 4) by unfold emB3; ring,
      abs_mul, abs_of_nonpos (sub_nonpos.mpr hsq)]
    change a * (-((u - 1 / 2)^2 - 1 / 4)) = _
    rw [← sq_abs (u - 1 / 2)]
    change a * (-(a^2 - 1 / 4)) = _
    ring
  rw [heq]
  have hfac : 0 ≤ (a - 7 / 24)^2 * (a + 7 / 12) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [ha0, hfac]

private noncomputable def emPeriodic (x : ℝ) : ℂ := (emB3 (Int.fract x) : ℝ)
private noncomputable def emKernel (N : ℝ) : ℝ → ℂ := (Ioi N).indicator emPeriodic

private lemma emPeriodic_norm_le (x : ℝ) : ‖emPeriodic x‖ ≤ 1 / 20 := by
  rw [emPeriodic, Complex.norm_real, Real.norm_eq_abs]
  exact emB3_abs_le (Int.fract_nonneg _) (Int.fract_lt_one _).le

private lemma emKernel_norm_le (N x : ℝ) : ‖emKernel N x‖ ≤ 1 / 20 := by
  by_cases hx : x ∈ Ioi N
  · simpa [emKernel, hx] using emPeriodic_norm_le x
  · simp [emKernel, hx]

private lemma emPeriodic_measurable : Measurable emPeriodic := by
  unfold emPeriodic emB3
  fun_prop

private lemma emKernel_measurable (N : ℝ) : Measurable (emKernel N) :=
  emPeriodic_measurable.indicator measurableSet_Ioi

private lemma emKernel_locallyIntegrable (N : ℝ) :
    LocallyIntegrableOn (emKernel N) (Ioi (0 : ℝ)) := by
  apply (locallyIntegrableOn_const (1 / 20 : ℝ)).mono
    (emKernel_measurable N).aestronglyMeasurable
  filter_upwards [] with x
  simpa [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    using emKernel_norm_le N x

private lemma emKernel_bigO_top (N : ℝ) :
    emKernel N =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  refine Asymptotics.isBigO_iff.2 ⟨1 / 20, Eventually.of_forall (fun x => ?_)⟩
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using emKernel_norm_le N x

private lemma emKernel_bigO_zero {N : ℝ} (hN : 0 < N) (b : ℝ) :
    emKernel N =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-b)) := by
  refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hN)] with x hx
  have hx' : x ∉ Ioi N := fun h : N < x => (lt_trans h hx).false
  simp [emKernel, hx']

private lemma emMellin_differentiableAt {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (emKernel N)) (-s - 2) := by
  apply mellin_differentiableAt_of_isBigO_rpow (emKernel_locallyIntegrable N)
    (emKernel_bigO_top N) _ (emKernel_bigO_zero hN ((-s - 2).re - 1))
  · norm_num [Complex.sub_re, Complex.neg_re]
  · norm_num [Complex.sub_re, Complex.neg_re]
    linarith

private lemma emMellin_eq {N : ℝ} (hN : 0 < N) (s : ℂ) :
    mellin (emKernel N) (-s - 2) =
      ∫ x in Ioi N, (x : ℂ) ^ (-s - 3) * emPeriodic x := by
  unfold mellin
  rw [show -s - 2 - 1 = -s - 3 by ring]
  have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (-s - 3) • emKernel N x)
      ((Ioi N).indicator (fun x : ℝ => (x : ℂ) ^ (-s - 3) * emPeriodic x))
      (Ioi 0) := by
    intro x _
    by_cases hx : x ∈ Ioi N <;> simp [emKernel, hx, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hN.le)]

private lemma emMellin_norm {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    ‖mellin (emKernel N) (-s - 2)‖ ≤ (1 / 20) * (N ^ (-s.re - 2) / (s.re + 2)) := by
  rw [emMellin_eq hN]
  have hi : IntegrableOn (fun x : ℝ => (1 / 20 : ℝ) * x ^ (-s.re - 3)) (Ioi N) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 3 < -1) hN).const_mul _
  calc
    _ ≤ ∫ x in Ioi N, (1 / 20 : ℝ) * x ^ (-s.re - 3) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := N))] with x hx
      have hxpos : 0 < x := hN.trans hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      simp only [Complex.sub_re, Complex.neg_re]
      norm_num
      exact (mul_le_mul_of_nonneg_left (emPeriodic_norm_le x)
        (Real.rpow_nonneg hxpos.le _)).trans_eq (mul_comm _ _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 3 < -1) hN]
      rw [show -s.re - 3 + 1 = -s.re - 2 by ring]
      rw [show -s.re - 2 = -(s.re + 2) by ring, div_neg, neg_div, neg_neg]

private noncomputable def emPow (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)
private noncomputable def emPow₁ (s : ℂ) (x : ℝ) : ℂ := -s * (x : ℂ) ^ (-s - 1)
private noncomputable def emPow₂ (s : ℂ) (x : ℝ) : ℂ := s * (s + 1) * (x : ℂ) ^ (-s - 2)
private noncomputable def emPow₃ (s : ℂ) (x : ℝ) : ℂ := -s * (s + 1) * (s + 2) * (x : ℂ) ^ (-s - 3)

private lemma emPow_derivatives {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (emPow s) (emPow₁ s x) x ∧
      HasDerivAt (emPow₁ s) (emPow₂ s x) x ∧
      HasDerivAt (emPow₂ s) (emPow₃ s x) x := by
  have hne (k : ℕ) : -s - (k : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.zero_re] at hr
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith
  have hne0 : -s ≠ 0 := by simpa using hne 0
  have hne1 : -s - 1 ≠ 0 := by simpa using hne 1
  have hne2 : -s - 2 ≠ 0 := by simpa using hne 2
  refine ⟨hasDerivAt_ofReal_cpow_const hx.ne' hne0, ?_, ?_⟩
  · have h := (hasDerivAt_ofReal_cpow_const hx.ne' hne1).const_mul (-s)
    rw [show -s - 1 - 1 = -s - 2 by ring] at h
    exact h.congr_deriv (by simp only [emPow₂]; ring)
  · have h := (hasDerivAt_ofReal_cpow_const hx.ne' hne2).const_mul (s * (s + 1))
    rw [show -s - 2 - 1 = -s - 3 by ring] at h
    exact h.congr_deriv (by simp only [emPow₃]; ring)

private noncomputable def emPrimitive (s : ℂ) (a x : ℝ) : ℂ :=
  (↑(emB1 (x-a)) : ℂ) * emPow s x - (↑(emB2 (x-a)) : ℂ) * emPow₁ s x / 2 +
    (↑(emB3 (x-a)) : ℂ) * emPow₂ s x / 6

private lemma emPrimitive_derivative {s : ℂ} (hs : 0 < s.re) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (emPrimitive s a)
      (emPow s x + (↑(emB3 (x-a)) : ℂ) * emPow₃ s x / 6) x := by
  rcases emPow_derivatives hs hx with ⟨h0, h1, h2⟩
  have hu := (hasDerivAt_id x).sub_const a
  have hb1 : HasDerivAt (fun t : ℝ => emB1 (t-a)) 1 x := hu.sub_const _
  have hb2 : HasDerivAt (fun t : ℝ => emB2 (t - a)) (2 * emB1 (x - a)) x := by
    have h := ((hu.pow 2).sub hu).add_const (1 / 6 : ℝ)
    have hfn : (fun t : ℝ => emB2 (t - a)) = fun t : ℝ => ((id t - a) ^ 2 - (id t - a)) + 1 / 6 := by
      ext t; simp [emB2]
    rw [hfn]
    exact h.congr_deriv (by simp [emB1]; ring)
  have hb3 : HasDerivAt (fun t : ℝ => emB3 (t - a)) (3 * emB2 (x - a)) x := by
    have h := (hu.mul hb1).mul (hu.sub_const (1 : ℝ))
    have hfn : (fun t : ℝ => emB3 (t - a)) = fun t : ℝ => (id t - a) * emB1 (t - a) * (id t - a - 1) := by
      ext t; simp [emB3, emB1]
    rw [hfn]
    exact h.congr_deriv (by simp [emB2, emB1]; ring)
  have h := ((hb1.ofReal_comp.mul h0).sub ((hb2.ofReal_comp.mul h1).div_const 2)).add
    ((hb3.ofReal_comp.mul h2).div_const 6)
  convert h using 1 <;> first | rfl | (push_cast; ring)

private lemma em_cell {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    (∫ x in a..(a+1), emPow s x + (↑(emB3 (x-a)) : ℂ) * emPow₃ s x / 6) =
      (emPow s a + emPow s (a+1))/2 + (emPow₁ s a - emPow₁ s (a+1))/12 := by
  have ha1 : a ≤ a + 1 := by linarith
  have hpos (x : ℝ) (hx : x ∈ uIcc a (a+1)) : 0 < x := by
    rw [uIcc_of_le ha1] at hx
    exact ha.trans_le hx.1
  have hcont : ContinuousOn (fun x : ℝ =>
      emPow s x + (↑(emB3 (x-a)) : ℂ) * emPow₃ s x / 6) (uIcc a (a+1)) := by
    apply ContinuousOn.add
    · exact fun x hx => (emPow_derivatives hs (hpos x hx)).1.continuousAt.continuousWithinAt
    · apply ContinuousOn.div_const
      apply ContinuousOn.mul
      · unfold emB3
        fun_prop
      · unfold emPow₃
        apply ContinuousOn.const_mul
        exact fun x hx => (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (hpos x hx).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => emPrimitive_derivative hs a (hpos x hx)) hcont.intervalIntegrable]
  unfold emPrimitive
  rw [show a+1-a = 1 by ring, sub_self]
  norm_num [emB1, emB2, emB3]
  ring


private lemma emPeriodic_eq_cell (n : ℕ) {x : ℝ} (hx : x ∈ Icc (n : ℝ) ((n : ℝ)+1)) :
    emPeriodic x = (emB3 (x-(n : ℝ)) : ℝ) := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · have hfloor : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1, by exact_mod_cast hlt⟩
    unfold emPeriodic Int.fract
    rw [hfloor, Int.cast_natCast]
  · rw [← Nat.cast_succ] 
    norm_num [emPeriodic, emB3, show ((n+1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring]

private noncomputable def emFullIntegrand (s : ℂ) (x : ℝ) : ℂ :=
  emPow s x + emPeriodic x * emPow₃ s x / 6

private lemma em_cell_periodic {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 0 < n) :
    (∫ x in (n : ℝ)..((n : ℝ)+1), emFullIntegrand s x) =
      (emPow s n + emPow s ((n : ℝ)+1))/2 +
        (emPow₁ s n - emPow₁ s ((n : ℝ)+1))/12 := by
  calc
    _ = ∫ x in (n : ℝ)..((n : ℝ)+1),
        emPow s x + (↑(emB3 (x-(n : ℝ))) : ℂ) * emPow₃ s x / 6 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hx
      rw [emFullIntegrand, emPeriodic_eq_cell n hx]
    _ = _ := em_cell hs (Nat.cast_pos.mpr hn)

private lemma emPeriodic_cpow_integrableOn {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 3) * emPeriodic x) (Ioi N) := by
  have htop : (-s - 2).re < 0 := by
    norm_num [Complex.sub_re, Complex.neg_re]
    linarith
  have hbot : (-s - 2).re - 1 < (-s - 2).re := by linarith
  have hmc := mellinConvergent_of_isBigO_rpow (emKernel_locallyIntegrable N)
    (emKernel_bigO_top N) htop (emKernel_bigO_zero hN _) hbot
  unfold MellinConvergent at hmc
  rw [show -s - 2 - 1 = -s - 3 by ring] at hmc
  apply (integrableOn_congr_fun (g := fun x : ℝ => (x : ℂ) ^ (-s - 3) * emPeriodic x)
    (s := Ioi N) ?_ measurableSet_Ioi).1 (hmc.mono_set (Ioi_subset_Ioi hN.le))
  intro x hx
  simp [emKernel, hx, smul_eq_mul]

private noncomputable def emCoeff (s : ℂ) : ℂ := -s * (s+1) * (s+2) / 6
private noncomputable def emRemainder (N : ℕ) (s : ℂ) : ℂ :=
  emCoeff s * mellin (emKernel N) (-s-2)

private lemma emFullIntegrand_eq (s : ℂ) (x : ℝ) :
    emFullIntegrand s x = emPow s x + emCoeff s * ((x : ℂ) ^ (-s - 3) * emPeriodic x) := by
  unfold emFullIntegrand emCoeff emPow₃
  ring

private lemma emPow_integrableOn {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (emPow s) (Ioi N) :=
  integrableOn_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) hN

private lemma emFullIntegrand_integrableOn {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (emFullIntegrand s) (Ioi N) := by
  simp only [show emFullIntegrand s = fun x : ℝ =>
    emPow s x + emCoeff s * ((x : ℂ) ^ (-s - 3) * emPeriodic x) from
    funext (emFullIntegrand_eq s)]
  exact (emPow_integrableOn hN hs).add
    ((emPeriodic_cpow_integrableOn hN (by linarith : 0 < s.re)).const_mul _)

private lemma em_finite_tail (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    (∑ j ∈ Finset.range k, emPow s ((N+j : ℕ) : ℝ)) =
      (∫ x in (N : ℝ)..((N+k : ℕ) : ℝ), emFullIntegrand s x) +
        (emPow s N - emPow s ((N+k : ℕ) : ℝ))/2 +
        (emPow₁ s ((N+k : ℕ) : ℝ) - emPow₁ s N)/12 := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi := emFullIntegrand_integrableOn hNpos hs
  have hint {a b : ℝ} (ha : (N : ℝ) ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (emFullIntegrand s) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hi.mono_set fun _ hx => ha.trans_lt hx.1)
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : N ≤ N+k := by omega
    have hn' : (N : ℝ) ≤ ((N+k : ℕ) : ℝ) := Nat.cast_le.mpr hn
    have hstep : ((N+k : ℕ) : ℝ) ≤ ((N+k : ℕ) : ℝ) + 1 := by linarith
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hn') (hint hn' hstep)
    have hcell := em_cell_periodic (by linarith : 0 < s.re) (n := N+k) (by omega)
    rw [Finset.sum_range_succ, ih,
      show ((N+k.succ : ℕ) : ℝ) = ((N+k : ℕ) : ℝ)+1 by push_cast; ring, ← hsum, hcell]
    ring

private lemma em_cpow_tendsto_zero {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (tendsto_rpow_neg_atTop (neg_pos.mpr hz)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [neg_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private lemma em_tail_eq_of_re_gt_one (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    (∑' j : ℕ, emPow s ((N+j : ℕ) : ℝ)) =
      (N : ℂ) ^ (1-s) / (s-1) + (N : ℂ) ^ (-s)/2 + s*(N : ℂ)^(-s-1)/12 +
        emRemainder N s := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspos : 0 < s.re := by linarith
  let a : ℕ → ℝ := fun k => (N+k : ℕ)
  have ha : Tendsto a atTop atTop := by
    have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [a, Nat.cast_add] using tendsto_atTop_add_const_left atTop (N : ℝ) hcast
  have hsummable : Summable (fun j : ℕ => emPow s (a j)) := by
    rw [show (fun j : ℕ => emPow s (a j)) =
      fun j : ℕ => 1 / ((j+N : ℕ) : ℂ) ^ s by
      ext j
      simp [a, emPow, Complex.cpow_neg, one_div, Nat.add_comm]
    ]
    exact (summable_nat_add_iff N).2 (Complex.summable_one_div_nat_cpow.mpr hs)
  have hpsum := hsummable.hasSum.tendsto_sum_nat
  have hp : Tendsto (fun k : ℕ => emPow s (a k)) atTop (𝓝 0) :=
    (em_cpow_tendsto_zero (z := -s) (by rw [Complex.neg_re]; linarith)).comp ha
  have hp₁ : Tendsto (fun k : ℕ => emPow₁ s (a k)) atTop (𝓝 0) := by
    have h := (em_cpow_tendsto_zero (z := -s-1) (by
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith)).comp ha
    simpa [emPow₁, Function.comp_def] using h.const_mul (-s)
  have hi := intervalIntegral_tendsto_integral_Ioi (N : ℝ)
    (emFullIntegrand_integrableOn hNpos hs) ha
  have hlim := (hi.add ((hp.const_sub (emPow s N)).div_const 2)).add
    ((hp₁.sub_const (emPow₁ s N)).div_const 12)
  have hlim' := hlim.congr' (Eventually.of_forall (fun k => (em_finite_tail N hN hs k).symm))
  have heq := tendsto_nhds_unique hpsum hlim'
  simp only [sub_zero, zero_sub] at heq
  have hi' : (∫ x in Ioi (N : ℝ), emFullIntegrand s x) =
      (∫ x in Ioi (N : ℝ), emPow s x) + emRemainder N s := by
    simp_rw [emFullIntegrand_eq]
    rw [integral_add (emPow_integrableOn hNpos hs)
      ((emPeriodic_cpow_integrableOn hNpos hspos).const_mul _), integral_const_mul,
      emRemainder, emMellin_eq hNpos]
  have hIP : (∫ x in Ioi (N : ℝ), emPow s x) = (N : ℂ) ^ (1-s) / (s-1) := by
    rw [show emPow s = fun x : ℝ => (x : ℂ) ^ (-s) from rfl,
      integral_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) hNpos]
    push_cast
    rw [show -s+1 = 1-s by ring, show 1-s = -(s-1) by ring, neg_div_neg_eq]
  rw [heq, hi', hIP]
  simp only [emPow, emPow₁, Complex.ofReal_natCast]
  ring

private lemma em_eq_of_re_gt_one (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = emMain N s + emRemainder N s := by
  have hζ : riemannZeta s = ∑' n : ℕ, ((((n+1 : ℕ) : ℂ)) ^ (-s)) := by
    simpa only [Nat.cast_add, Nat.cast_one, Complex.cpow_neg, one_div] using
      zeta_eq_tsum_one_div_nat_add_one_cpow hs
  let g : ℕ → ℂ := fun n => (((n+1 : ℕ) : ℂ)) ^ (-s)
  have hg : Summable g := by
    simp only [g, Complex.cpow_neg, ← one_div]
    exact (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hs)
  have hsplit := hg.sum_add_tsum_nat_add (N - 1)
  have hshift : (fun n : ℕ => g (n+(N-1))) = fun n : ℕ => emPow s ((N+n : ℕ) : ℝ) := by
    funext n
    have hn : n+(N-1)+1 = N+n := by omega
    simp only [g, hn, emPow, Complex.ofReal_natCast]
  rw [hshift, em_tail_eq_of_re_gt_one N hN hs] at hsplit
  rw [hζ, ← hsplit]
  unfold emMain
  ring

private noncomputable def emRegularized (N : ℕ) (s : ℂ) : ℂ :=
  (s-1) * ((∑ n ∈ Finset.range (N-1), (((n+1 : ℕ) : ℂ) ^ (-s))) +
    (N : ℂ)^(-s)/2 + s*(N : ℂ)^(-s-1)/12 + emRemainder N s) +
      (N : ℂ)^(1-s)

private lemma emRegularized_eq (N : ℕ) {s : ℂ} (h1 : s ≠ 1) :
    emRegularized N s = (s-1) * (emMain N s + emRemainder N s) := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  unfold emRegularized emMain
  field_simp
  ring

private lemma emRegularized_differentiableAt (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (emRegularized N) s := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM : DifferentiableAt ℂ (fun z : ℂ => mellin (emKernel N) (-z - 2)) s := by
    have hf : DifferentiableAt ℂ (fun z : ℂ => -z - 2) s :=
      (differentiableAt_id (𝕜 := ℂ)).neg.sub_const 2
    exact DifferentiableAt.comp (f := fun z : ℂ => -z - 2) s (emMellin_differentiableAt hNpos hs) hf
  have hR : DifferentiableAt ℂ (emRemainder N) s := by
    exact (show DifferentiableAt ℂ emCoeff s by unfold emCoeff; fun_prop).mul hM
  have hsum : DifferentiableAt ℂ
      (fun z : ℂ => ∑ n ∈ Finset.range (N-1), (((n+1 : ℕ) : ℂ) ^ (-z))) s := by
    apply DifferentiableAt.fun_sum
    intro n _
    exact differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  have hp₀ : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ)^(-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hbase)
  have hp₁ : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ)^(-z-1)) s :=
    (differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl hbase)
  have hp₂ : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ)^(1-z)) s :=
    (differentiableAt_id.const_sub 1).const_cpow (Or.inl hbase)
  exact ((differentiableAt_id.sub_const 1).mul (((hsum.add (hp₀.div_const 2)).add
    ((differentiableAt_id.mul hp₁).div_const 12)).add hR)).add hp₂

private lemma em_eq (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = emMain N s + emRemainder N s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add]
      have hb1 : b = 1 := by linarith
      rw [hb1, one_mul]; exact hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)
  have hconn : IsPreconnected U := hconv.isPreconnected
  have hDiff : DifferentiableOn ℂ (emRegularized N) U :=
    fun z hz => (emRegularized_differentiableAt N hN hz).differentiableWithinAt
  have hA : AnalyticOnNhd ℂ (emRegularized N) U := hDiff.analyticOnNhd hu
  have hζ : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hu
  have h₂ : (2 : ℂ) ∈ U := by norm_num [U]
  have hev : emRegularized N =ᶠ[𝓝 (2 : ℂ)] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz' : 1 < z.re := hz
    have hne : z ≠ 1 := by
      intro e
      rw [e, Complex.one_re] at hz'
      exact (lt_irrefl _) hz'
    rw [emRegularized_eq N hne, ← em_eq_of_re_gt_one N hN hz', riemannZeta_eq_inv_sub_mul hne]
    have hnz : z-1 ≠ 0 := sub_ne_zero.mpr hne
    rw [← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
  have he := (hA.eqOn_of_preconnected_of_eventuallyEq hζ hconn h₂ hev) hs
  rw [emRegularized_eq N h1] at he
  rw [riemannZeta_eq_inv_sub_mul h1, ← he, ← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr h1), one_mul]

theorem em_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s - emMain N s‖ ≤
      ‖s‖ * ‖s+1‖ * ‖s+2‖ * (N : ℝ) ^ (-s.re - 2) / (120 * (s.re+2)) := by
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [em_eq N hN hs h1, add_sub_cancel_left, emRemainder, norm_mul]
  calc
    _ ≤ ‖emCoeff s‖ * ((1/20) * ((N : ℝ)^(-s.re-2) / (s.re+2))) :=
      mul_le_mul_of_nonneg_left (emMellin_norm hNp hs) (norm_nonneg _)
    _ = _ := by
      simp only [emCoeff, norm_div, norm_mul, norm_neg]
      rw [show ‖(6 : ℂ)‖ = (6 : ℝ) by norm_num]
      have hpos : 0 < s.re + 2 := by linarith
      field_simp [hpos.ne']
      ring

end Euler

section ContourAll

open Set MeasureTheory
open scoped Topology ComplexConjugate


def heightPoint (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem heightPoint_re (x t : ℝ) : (heightPoint x t).re = x := by
  simp [heightPoint, Complex.mul_re]

@[simp] theorem heightPoint_im (x t : ℝ) : (heightPoint x t).im = t := by
  simp [heightPoint, Complex.mul_im]

@[simp] theorem heightPoint_zero (x : ℝ) : heightPoint x 0 = (x : ℂ) := by
  simp [heightPoint]

@[simp] theorem conj_heightPoint (x t : ℝ) : conj (heightPoint x t) = heightPoint x (-t) := by
  apply Complex.ext <;> simp

noncomputable def primitiveZetaRegular : ℂ → ℂ :=
  Classical.choose differentiable_riemannZeta₀.isExactOn_univ

theorem primitiveZetaRegular_deriv (z : ℂ) :
    HasDerivAt primitiveZetaRegular (riemannZeta₀ z) z :=
  Classical.choose_spec differentiable_riemannZeta₀.isExactOn_univ z (Set.mem_univ _)

noncomputable def leftZetaPrimitive (z : ℂ) : ℂ :=
  primitiveZetaRegular z + Complex.log (1 - z)

noncomputable def upperZetaPrimitive (z : ℂ) : ℂ :=
  primitiveZetaRegular z + Complex.log (z - 1)

theorem leftZetaPrimitive_deriv {z : ℂ} (hz : z.re < 1) :
    HasDerivAt leftZetaPrimitive (riemannZeta z) z := by
  have hn : z ≠ 1 := fun h => by simp [h] at hz
  have hl : 1 - z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (by simpa using sub_pos.mpr hz))
  have hh := (Complex.hasDerivAt_log hl).comp z ((hasDerivAt_id z).const_sub (1 : ℂ))
  have hs : (1 - z)⁻¹ * (-1) = (z - 1)⁻¹ := by
    rw [show 1 - z = -(z - 1) by ring, inv_neg]
    ring
  rw [hs] at hh
  have h := (primitiveZetaRegular_deriv z).add hh
  rw [add_comm (riemannZeta₀ z), ← riemannZeta_eq_inv_sub_add hn] at h
  exact h

theorem upperZetaPrimitive_deriv {z : ℂ} (hz : z - 1 ∈ Complex.slitPlane) :
    HasDerivAt upperZetaPrimitive (riemannZeta z) z := by
  have hn : z ≠ 1 := sub_ne_zero.mp (Complex.slitPlane_ne_zero hz)
  have hh := (Complex.hasDerivAt_log hz).comp z ((hasDerivAt_id z).sub_const 1)
  rw [mul_one] at hh
  have h := (primitiveZetaRegular_deriv z).add hh
  rw [add_comm (riemannZeta₀ z), ← riemannZeta_eq_inv_sub_add hn] at h
  exact h

theorem integral_affine_deriv {f G : ℂ → ℂ} {z d : ℂ} {a b : ℝ}
    (h : ∀ u ∈ uIcc a b, HasDerivAt G (f (z + (u : ℂ) * d)) (z + (u : ℂ) * d))
    (hf : ∀ u ∈ uIcc a b, ContinuousAt f (z + (u : ℂ) * d)) :
    (∫ u in a..b, d * f (z + (u : ℂ) * d)) =
      G (z + (b : ℂ) * d) - G (z + (a : ℂ) * d) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    have ha : HasDerivAt (fun w : ℂ => z + w * d) d u := by
      simpa using (((hasDerivAt_id (u : ℂ)).mul_const d).const_add z)
    simpa [Function.comp_def, mul_comm] using (((h u hu).comp (u : ℂ) ha).comp_ofReal)
  · apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro u hu
    have hc : Continuous (fun u : ℝ => z + (u : ℂ) * d) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcomp : ContinuousAt (fun u : ℝ => f (z + (u : ℂ) * d)) u :=
      ContinuousAt.comp (f := fun u : ℝ => z + (u : ℂ) * d) (hf u hu) hc.continuousAt
    exact hcomp.continuousWithinAt

theorem zeta_vertical_primitive {G : ℂ → ℂ} {x a b : ℝ}
    (h : ∀ u ∈ uIcc a b, HasDerivAt G (riemannZeta (heightPoint x u)) (heightPoint x u))
    (hn : ∀ u ∈ uIcc a b, heightPoint x u ≠ 1) :
    Complex.I * (∫ u in a..b, riemannZeta (heightPoint x u)) =
      G (heightPoint x b) - G (heightPoint x a) := by
  rw [← intervalIntegral.integral_const_mul]
  exact integral_affine_deriv h (fun u hu => (differentiableAt_riemannZeta (hn u hu)).continuousAt)

theorem zeta_horizontal_primitive {G : ℂ → ℂ} {a b t : ℝ}
    (h : ∀ u ∈ uIcc a b, HasDerivAt G (riemannZeta (heightPoint u t)) (heightPoint u t))
    (hn : ∀ u ∈ uIcc a b, heightPoint u t ≠ 1) :
    (∫ u in a..b, riemannZeta (heightPoint u t)) =
      G (heightPoint b t) - G (heightPoint a t) := by
  have ha (u : ℝ) : (t : ℂ) * Complex.I + (u : ℂ) * 1 = heightPoint u t := by
    simp [heightPoint, add_comm]
  simpa only [ha, one_mul] using
    (integral_affine_deriv (f := riemannZeta) (G := G) (z := (t : ℂ) * Complex.I)
      (d := 1) (a := a) (b := b) (fun u hu => by simpa only [ha] using h u hu)
      (fun u hu => by simpa only [ha] using (differentiableAt_riemannZeta (hn u hu)).continuousAt))

noncomputable def segmentZeta (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (1 - 2 * s) * riemannZeta (s + (u : ℂ) * (1 - 2 * s))

theorem segmentZeta_eq_primitive {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    segmentZeta s = leftZetaPrimitive (1 - s) - leftZetaPrimitive s := by
  have hpath {u : ℝ} (hu : u ∈ uIcc (0 : ℝ) 1) :
      (s + (u : ℂ) * (1 - 2 * s)).re < 1 := by
    rw [uIcc_of_le zero_le_one] at hu
    have h'' := mul_nonneg hu.1 hs0.le
    have h1' : 0 < (1-u)*(1-s.re) + u*s.re := by
      rcases eq_or_lt_of_le hu.2 with hu' | hu'
      · rw [hu']; simpa using hs0
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu') (sub_pos.mpr hs1)) h''
    simp [Complex.mul_re]
    nlinarith only [h1']
  have hh := integral_affine_deriv (G := leftZetaPrimitive) (f := riemannZeta)
    (z := s) (d := 1 - 2*s) (a := 0) (b := 1)
    (fun u hu => leftZetaPrimitive_deriv (hpath hu))
    (fun u hu => (differentiableAt_riemannZeta (fun he => by simpa [he] using hpath hu)).continuousAt)
  have he : s + ((1 : ℝ) : ℂ) * (1 - 2*s) = 1-s := by norm_num; ring
  simpa only [segmentZeta, he, Complex.ofReal_zero, zero_mul, add_zero] using hh

theorem segmentZeta_reflection {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    segmentZeta (1 - s) = -segmentZeta s := by
  have hb0 : 0 < (1 - s).re := by simpa using sub_pos.mpr hs1
  have hb1 : (1 - s).re < 1 := by simp; linarith
  rw [segmentZeta_eq_primitive hb0 hb1, segmentZeta_eq_primitive hs0 hs1]
  rw [show 1 - (1 - s) = s by ring]
  ring

theorem segmentZeta_conj (s : ℂ) : segmentZeta (conj s) = conj (segmentZeta s) := by
  unfold segmentZeta
  rw [← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [map_mul, map_sub, map_one, map_ofNat, Complex.conj_ofReal, ← riemannZeta_conj, map_add]



noncomputable def verticalZetaRe (x t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (riemannZeta (heightPoint x u)).re

lemma zeta_height_vertical_ne_one {x : ℝ} (hx : x ≠ 1) (t : ℝ) :
    heightPoint x t ≠ 1 :=
  fun h => hx (by simpa using congrArg Complex.re h)

lemma zeta_height_horizontal_ne_one {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    heightPoint x t ≠ 1 :=
  fun h => ht (by simpa using congrArg Complex.im h)

lemma verticalZeta_intervalIntegrable {x : ℝ} (hx : x ≠ 1) (a b : ℝ) :
    IntervalIntegrable (fun u => riemannZeta (heightPoint x u)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro u _
  have hc : Continuous (fun u : ℝ => heightPoint x u) := by unfold heightPoint; fun_prop
  exact (differentiableAt_riemannZeta (zeta_height_vertical_ne_one hx u)).continuousAt.comp_continuousWithinAt
    hc.continuousWithinAt

lemma horizontalZeta_intervalIntegrable {t : ℝ} (ht : t ≠ 0) (a b : ℝ) :
    IntervalIntegrable (fun u => riemannZeta (heightPoint u t)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro u _
  have hc : Continuous (fun u : ℝ => heightPoint u t) := by unfold heightPoint; fun_prop
  have hcomp : ContinuousAt (fun u : ℝ => riemannZeta (heightPoint u t)) u :=
    ContinuousAt.comp (f := fun u : ℝ => heightPoint u t)
      (differentiableAt_riemannZeta (zeta_height_horizontal_ne_one ht u)).continuousAt
      hc.continuousAt
  exact hcomp.continuousWithinAt

lemma leftZeta_vertical (x t : ℝ) (hx : x < 1) :
    Complex.I * (∫ u in (0 : ℝ)..t, riemannZeta (heightPoint x u)) =
      leftZetaPrimitive (heightPoint x t) - leftZetaPrimitive (x : ℂ) := by
  simpa only [heightPoint_zero] using
    (zeta_vertical_primitive (x := x) (a := 0) (b := t)
      (fun u _ => leftZetaPrimitive_deriv (by simpa using hx))
      (fun u _ => zeta_height_vertical_ne_one hx.ne u))

lemma leftZeta_vertical_im (x t : ℝ) (hx : x < 1) :
    verticalZetaRe x t = (leftZetaPrimitive (heightPoint x t)).im - (leftZetaPrimitive (x : ℂ)).im := by
  have h := congrArg Complex.im (leftZeta_vertical x t hx)
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, Complex.sub_im] at h
  have hre := intervalIntegral.intervalIntegral_re (verticalZeta_intervalIntegrable hx.ne 0 t)
  simp only [RCLike.re_to_complex] at hre
  simpa only [verticalZetaRe, hre, Complex.ofReal_ofNat] using h

lemma rightZeta_vertical_im (t : ℝ) :
    verticalZetaRe 2 t = (upperZetaPrimitive (heightPoint 2 t)).im - (upperZetaPrimitive (2 : ℂ)).im := by
  have hd := zeta_vertical_primitive (x := 2) (a := 0) (b := t)
    (fun u _ => upperZetaPrimitive_deriv (Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simp))))
    (fun u _ => zeta_height_vertical_ne_one (by norm_num) u)
  have h := congrArg Complex.im hd
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, Complex.sub_im, heightPoint_zero] at h
  have hre := intervalIntegral.intervalIntegral_re (verticalZeta_intervalIntegrable (x := 2) (by norm_num) 0 t)
  simp only [RCLike.re_to_complex] at hre
  simpa only [verticalZetaRe, hre, Complex.ofReal_ofNat] using h

lemma riemannZeta_real_im (x : ℝ) : (riemannZeta (x : ℂ)).im = 0 := by
  have h := congrArg Complex.im (riemannZeta_conj (x : ℂ))
  simp at h
  linarith

lemma regularZeta_real_im (x : ℝ) : (riemannZeta₀ (x : ℂ)).im = 0 := by
  by_cases hx : (x : ℂ) = 1
  · simp [hx]
  · simp [riemannZeta₀, hx, riemannZeta_real_im, Complex.inv_im]

lemma primitiveRegular_real_im_constant (a b : ℝ) :
    (primitiveZetaRegular (b : ℂ)).im = (primitiveZetaRegular (a : ℂ)).im := by
  have h := integral_affine_deriv (f := riemannZeta₀) (G := primitiveZetaRegular)
    (z := 0) (d := 1) (a := a) (b := b)
    (fun z _ => primitiveZetaRegular_deriv (0 + (z : ℂ) * 1))
    (fun _ _ => differentiable_riemannZeta₀.continuous.continuousAt)
  have hc : IntervalIntegrable (fun x : ℝ => riemannZeta₀ (x : ℂ)) volume a b :=
    (differentiable_riemannZeta₀.continuous.comp Complex.continuous_ofReal).intervalIntegrable a b
  have he : (∫ x in a..b, riemannZeta₀ (x : ℂ)) =
      primitiveZetaRegular (b : ℂ) - primitiveZetaRegular (a : ℂ) := by simpa using h
  have hI := congrArg Complex.im he
  have him := intervalIntegral.intervalIntegral_im hc
  simp only [RCLike.im_to_complex] at him
  rw [← him] at hI
  simp [regularZeta_real_im] at hI
  linarith

lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg, Real.arctan_tan h.1 h.2]

lemma leftZetaPrimitive_real_im (x : ℝ) (hx : x < 1) :
    (leftZetaPrimitive (x : ℂ)).im = (primitiveZetaRegular (x : ℂ)).im := by
  have h : 0 < ((1 : ℂ) - (x : ℂ)).re := by simpa using sub_pos.mpr hx
  simp [leftZetaPrimitive, Complex.log_im, arg_eq_arctan_of_re_pos h]

lemma upperZetaPrimitive_at_two_im :
    (upperZetaPrimitive (2 : ℂ)).im = (primitiveZetaRegular (2 : ℂ)).im := by
  norm_num [upperZetaPrimitive, Complex.log_one]

lemma left_upper_primitive_im {z : ℂ} (hz : 0 < z.im) :
    (leftZetaPrimitive z).im = (upperZetaPrimitive z).im - Real.pi := by
  have hp : 0 < (z - 1).im := by simpa using hz
  rw [leftZetaPrimitive, upperZetaPrimitive, show (1 : ℂ) - z = -(z - 1) by ring]
  simp only [Complex.add_im, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hp]
  ring

theorem zeta_vertical_transfer (x t : ℝ) (hx : x < 1) (ht : 0 < t) :
    verticalZetaRe x t =
      verticalZetaRe 2 t - (∫ v in x..(2 : ℝ), (riemannZeta (heightPoint v t)).im) - Real.pi := by
  have hd := zeta_horizontal_primitive (G := upperZetaPrimitive) (a := x) (b := 2) (t := t)
    (fun u _ => upperZetaPrimitive_deriv (Complex.mem_slitPlane_iff.mpr
      (Or.inr (by simpa using ht.ne'))))
    (fun u _ => zeta_height_horizontal_ne_one ht.ne' u)
  have hm := congrArg Complex.im hd
  have him := intervalIntegral.intervalIntegral_im (horizontalZeta_intervalIntegrable ht.ne' x 2)
  simp only [RCLike.im_to_complex] at him
  rw [← him] at hm
  simp only [Complex.sub_im] at hm
  rw [leftZeta_vertical_im x t hx, rightZeta_vertical_im t,
    left_upper_primitive_im (by simpa using ht), leftZetaPrimitive_real_im x hx,
    upperZetaPrimitive_at_two_im]
  have hconst := primitiveRegular_real_im_constant x 2
  simp only [Complex.ofReal_ofNat] at hconst
  linarith only [hm, hconst]

lemma vertical_integral_neg (x t : ℝ) :
    (∫ u in (0 : ℝ)..(-t), riemannZeta (heightPoint x u)) =
      -conj (∫ u in (0 : ℝ)..t, riemannZeta (heightPoint x u)) := by
  have hecs :
      (∫ u in (0 : ℝ)..t, riemannZeta (heightPoint x (-u))) =
        conj (∫ u in (0 : ℝ)..t, riemannZeta (heightPoint x u)) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [← conj_heightPoint, riemannZeta_conj]
  have hcomp := intervalIntegral.integral_comp_neg (fun u : ℝ => riemannZeta (heightPoint x u)) (a := 0) (b := t)
  simp only [neg_zero] at hcomp
  rw [show (fun u : ℝ => riemannZeta (heightPoint x (-u))) = fun x_1 => riemannZeta (heightPoint x (-x_1)) from rfl] at hecs
  rw [hcomp, intervalIntegral.integral_symm (a := 0) (b := -t)] at hecs
  have hecs' := congrArg Neg.neg hecs
  simpa only [neg_neg] using hecs'

lemma verticalZetaRe_neg (x t : ℝ) (hx : x ≠ 1) :
    verticalZetaRe x (-t) = -verticalZetaRe x t := by
  have h := congrArg Complex.re (vertical_integral_neg x t)
  have h1 := intervalIntegral.intervalIntegral_re (verticalZeta_intervalIntegrable hx 0 (-t))
  have h2 := intervalIntegral.intervalIntegral_re (verticalZeta_intervalIntegrable hx 0 t)
  simp only [RCLike.re_to_complex] at h1 h2
  simpa only [verticalZetaRe, h1, h2, Complex.neg_re, Complex.conj_re] using h

lemma leftZeta_conj_re (x t : ℝ) (hx : x < 1) :
    (leftZetaPrimitive (heightPoint x (-t))).re = (leftZetaPrimitive (heightPoint x t)).re := by
  have h := leftZeta_vertical x (-t) hx
  rw [vertical_integral_neg] at h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.re (leftZeta_vertical x t hx)
  simp [Complex.mul_re] at h₁ h₂
  linarith

theorem segmentZeta_im_eq_paired_vertical (x t : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (segmentZeta (heightPoint x t)).im = -(verticalZetaRe x t + verticalZetaRe (1-x) t) := by
  have hfix : 1 - heightPoint x t = heightPoint (1-x) (-t) := by
    apply Complex.ext <;> simp
  have hb : 1 - x < 1 := by linarith [hx.1]
  rw [segmentZeta_eq_primitive (by simpa using hx.1) (by simpa using hx.2), hfix, Complex.sub_im]
  have h₁ := leftZeta_vertical_im x t hx.2
  have h₂ := leftZeta_vertical_im (1-x) (-t) hb
  rw [verticalZetaRe_neg _ _ hb.ne] at h₂
  have h₃ : (leftZetaPrimitive ((1-x : ℝ) : ℂ)).im = (leftZetaPrimitive (x : ℂ)).im := by
    rw [leftZetaPrimitive_real_im _ hb, leftZetaPrimitive_real_im _ hx.2]
    exact primitiveRegular_real_im_constant x (1-x)
  linarith only [h₁, h₂, h₃]

theorem segmentZeta_re_eq_horizontal (x t : ℝ) (hx : x ∈ Ioo (1/2 : ℝ) 1) :
    (segmentZeta (heightPoint x t)).re = -(∫ u in (1-x)..x, (riemannZeta (heightPoint u t)).re) := by
  have h0 : 0 < x := by linarith [hx.1]
  have hb : 1 - x < 1 := by linarith
  have hbound {u : ℝ} (hu : u ∈ uIcc (1 - x) x) : u < 1 := by
    rw [uIcc_of_le (by linarith [hx.1])] at hu
    exact hu.2.trans_lt hx.2
  have hd := zeta_horizontal_primitive (G := leftZetaPrimitive) (a := 1-x) (b := x) (t := t)
    (fun u hu => leftZetaPrimitive_deriv (by simpa using hbound hu))
    (fun u hu => zeta_height_vertical_ne_one (hbound hu).ne t)
  have hcont : IntervalIntegrable (fun u => riemannZeta (heightPoint u t)) volume (1-x) x := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hc : Continuous (fun u : ℝ => heightPoint u t) := by unfold heightPoint; fun_prop
    have hcomp : ContinuousAt (fun u : ℝ => riemannZeta (heightPoint u t)) u :=
      ContinuousAt.comp (f := fun u : ℝ => heightPoint u t)
        (differentiableAt_riemannZeta (zeta_height_vertical_ne_one (hbound hu).ne t)).continuousAt
        hc.continuousAt
    exact hcomp.continuousWithinAt
  have hd' := congrArg Complex.re hd
  have hre := intervalIntegral.intervalIntegral_re hcont
  simp only [RCLike.re_to_complex] at hre
  rw [← hre] at hd'
  have hfix : 1 - heightPoint x t = heightPoint (1-x) (-t) := by
    apply Complex.ext <;> simp
  rw [segmentZeta_eq_primitive (by simpa using h0) (by simpa using hx.2), hfix, Complex.sub_re,
    leftZeta_conj_re _ _ hb]
  simp only [Complex.sub_re] at hd'
  linarith only [hd']





theorem arctan_concave_nonnegative : ConcaveOn ℝ (Ici 0) Real.arctan := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Real.continuous_arctan.continuousOn
    (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt.differentiableWithinAt)
  intro a ha b hb hab
  have ha0 : 0 ≤ a := interior_subset ha
  have hb0 : 0 ≤ b := interior_subset hb
  rw [(Real.hasDerivAt_arctan a).deriv, (Real.hasDerivAt_arctan b).deriv]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha0 hb0)]

lemma arctan_three_gt_one : 1 < Real.arctan 3 := by
  have hr : Real.sqrt 3 < 3 := by
    calc Real.sqrt 3 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 := by norm_num
  have h := Real.arctan_strictMono hr
  rw [Real.arctan_sqrt_three] at h
  linarith [Real.pi_gt_three]

lemma arctan_two_mul_gt {t : ℝ} (ht : 0 < t) (ht' : t ≤ 3/2) :
    (2/3) * t < Real.arctan (2*t) := by
  let lam : ℝ := 2*t/3
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlam' : 0 ≤ 1-lam := by dsimp [lam]; linarith
  have h := arctan_concave_nonnegative.2 (show (3:ℝ) ∈ Ici 0 by norm_num)
    (show (0:ℝ) ∈ Ici 0 by norm_num) hlam.le hlam' (show lam + (1-lam) = 1 by ring)
  have hmul : 2*t = lam*3 := by dsimp [lam]; ring
  simp only [smul_eq_mul, mul_zero, add_zero, Real.arctan_zero] at h
  rw [← hmul] at h
  have h' := mul_lt_mul_of_pos_left arctan_three_gt_one hlam
  have h'' : (2/3) * t < lam * Real.arctan 3 := by
    dsimp [lam] at h' ⊢
    linarith
  exact h''.trans_le h

lemma arctan_paired_ge {x t : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    2 * Real.arctan (2*t) ≤ Real.arctan (t/x) + Real.arctan (t/(1-x)) := by
  have ha : 0 < x/t := div_pos hx.1 ht
  have hb : 0 < (1-x)/t := div_pos (sub_pos.mpr hx.2) ht
  have hC := arctan_concave_nonnegative.2 (show x/t ∈ Ici 0 from ha.le)
    (show (1-x)/t ∈ Ici 0 from hb.le)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hC
  have hm : (1/2 : ℝ)*(x/t)+(1/2)*((1-x)/t) = 1/(2*t) := by field_simp; ring
  rw [hm] at hC
  have hPa := Real.arctan_inv_of_pos ha
  have hPb := Real.arctan_inv_of_pos hb
  have hPc := Real.arctan_inv_of_pos (show 0 < 1/(2*t) by positivity)
  rw [inv_div] at hPa hPb
  rw [inv_div, div_one] at hPc
  linarith only [hC, hPa, hPb, hPc]

lemma leftLog_height_im (x t : ℝ) (hx : x < 1) :
    (Complex.log (1 - heightPoint x t)).im = -Real.arctan (t/(1-x)) := by
  have hp : 0 < ((1:ℂ) - heightPoint x t).re := by simpa using sub_pos.mpr hx
  rw [Complex.log_im, arg_eq_arctan_of_re_pos hp]
  simp [Complex.sub_im, Complex.sub_re, neg_div, Real.arctan_neg]

lemma verticalZetaRe_eq_regular_sub_arctan (x t : ℝ) (hx : x < 1) :
    verticalZetaRe x t =
      (∫ u in (0 : ℝ)..t, (riemannZeta₀ (heightPoint x u)).re) - Real.arctan (t / (1 - x)) := by
  have h := integral_affine_deriv (f := riemannZeta₀) (G := primitiveZetaRegular)
    (z := (x : ℂ)) (d := Complex.I) (a := 0) (b := t)
    (fun _ _ => primitiveZetaRegular_deriv _) (fun _ _ => differentiable_riemannZeta₀.continuous.continuousAt)
  rw [intervalIntegral.integral_const_mul] at h
  change Complex.I * (∫ u in (0:ℝ)..t, riemannZeta₀ (heightPoint x u)) =
    primitiveZetaRegular (heightPoint x t) - primitiveZetaRegular (heightPoint x 0) at h
  have hReg := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.sub_im, heightPoint_zero] at hReg
  have hInt : IntervalIntegrable (fun u => riemannZeta₀ (heightPoint x u)) volume 0 t := by
    apply Continuous.intervalIntegrable
    exact differentiable_riemannZeta₀.continuous.comp (by unfold heightPoint; fun_prop)
  have hre := intervalIntegral.intervalIntegral_re hInt
  simp only [RCLike.re_to_complex] at hre
  rw [← hre] at hReg
  have hl := leftZeta_vertical_im x t hx
  have hi : (leftZetaPrimitive (heightPoint x t)).im =
      (primitiveZetaRegular (heightPoint x t)).im - Real.arctan (t/(1-x)) := by
    rw [leftZetaPrimitive, Complex.add_im, leftLog_height_im _ _ hx]
    ring
  rw [hi, leftZetaPrimitive_real_im x hx] at hl
  linarith only [hl, hReg]

lemma low_regular_bound_from_error (x t : ℝ) (hx : x ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) (3/2))
    (hem : ‖riemannZeta₀ (heightPoint x t) - (1/2 + heightPoint x t / 12)‖ ≤
      ‖heightPoint x t‖ * ‖heightPoint x t + 1‖ * ‖heightPoint x t + 2‖ /
        (120*(x+2))) :
    (riemannZeta₀ (heightPoint x t)).re ≤ 2/3 := by
  have hNorm (k : ℝ) (hk : 0 ≤ k) (M : ℝ) (hM : 0 ≤ M)
      (h : (1+k)^2+(3/2)^2 ≤ M^2) : ‖heightPoint x t + (k:ℂ)‖ ≤ M := by
    apply (sq_le_sq₀ (norm_nonneg _) hM).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, heightPoint_re, heightPoint_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]
    have h₁ := mul_nonneg (sub_nonneg.mpr hx.2.le) (show 0 ≤ 1+x+2*k by linarith [hx.1])
    have h₂ := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 3/2+t by linarith [ht.1])
    nlinarith only [h, h₁, h₂]
  have hz : ‖heightPoint x t‖ ≤ 2 := by simpa using hNorm 0 (by norm_num) 2 (by norm_num) (by norm_num)
  have hz₁ : ‖heightPoint x t + 1‖ ≤ 5/2 := by
    simpa using hNorm 1 (by norm_num) (5/2) (by norm_num) (by norm_num)
  have hz₂ : ‖heightPoint x t + 2‖ ≤ 7/2 := by
    simpa using hNorm 2 (by norm_num) (7/2) (by norm_num) (by norm_num)
  have hprod : ‖heightPoint x t‖ * ‖heightPoint x t + 1‖ * ‖heightPoint x t + 2‖ ≤
      2 * (5/2) * (7/2) := by gcongr
  have hre_abs := Complex.abs_re_le_norm (riemannZeta₀ (heightPoint x t) - (1/2 + heightPoint x t / 12))
  have hres := (le_abs_self _).trans (hre_abs.trans hem)
  have hdiv : ‖heightPoint x t‖ * ‖heightPoint x t + 1‖ * ‖heightPoint x t + 2‖ /
        (120*(x+2)) ≤ 7/96 := by
    apply (div_le_iff₀ (by linarith [hx.1])).2
    nlinarith only [hprod, hx.1]
  apply le_trans hres at hdiv
  have hReal : (1/2 + heightPoint x t / 12 : ℂ).re = 1/2 + x/12 := by
    norm_num [heightPoint]
  rw [Complex.sub_re, hReal] at hdiv
  linarith [hx.2]

theorem low_height_sum_negative_of_bound
    (h : ∀ x ∈ Ioo (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) (3/2),
      (riemannZeta₀ (heightPoint x u)).re ≤ 2/3)
    {x t : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (ht' : t ≤ 3/2) :
    verticalZetaRe x t + verticalZetaRe (1-x) t < 0 := by
  have hb : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hbnd (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
      (∫ u in (0:ℝ)..t, (riemannZeta₀ (heightPoint z u)).re) ≤ (2/3)*t := by
    have hI : IntervalIntegrable (fun u => (riemannZeta₀ (heightPoint z u)).re) volume 0 t := by
      apply Continuous.intervalIntegrable
      exact Complex.continuous_re.comp
        (differentiable_riemannZeta₀.continuous.comp (by unfold heightPoint; fun_prop))
    have hi := intervalIntegral.integral_mono_on ht.le hI (intervalIntegrable_const (c := (2/3:ℝ)))
      (fun u hu => h z hz u ⟨hu.1, hu.2.trans ht'⟩)
    have hi' : (∫ u in (0:ℝ)..t, (riemannZeta₀ (heightPoint z u)).re) ≤ (2/3)*t := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
      linarith [hi]
    exact hi'
  rw [verticalZetaRe_eq_regular_sub_arctan x t hx.2,
    verticalZetaRe_eq_regular_sub_arctan (1-x) t hb.2, show 1-(1-x)=x by ring]
  linarith only [hbnd x hx, hbnd (1-x) hb, arctan_paired_ge hx ht, arctan_two_mul_gt ht ht']

theorem zeta_real_negative_of_bound
    (h : ∀ x ∈ Ioo (0:ℝ) 1, (riemannZeta₀ (x:ℂ)).re ≤ 2/3)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : (riemannZeta (x:ℂ)).re < 0 := by
  have hx1 : (x:ℂ) ≠ 1 := fun he => hx.2.ne (by exact_mod_cast he)
  rw [riemannZeta_eq_inv_sub_add hx1, Complex.add_re]
  have hp : (((x:ℂ)-1)⁻¹).re = ((x-1 : ℝ)⁻¹) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hp]
  have hinv : (x-1 : ℝ)⁻¹ ≤ -1 := by
    rw [inv_eq_one_div, div_le_iff_of_neg (sub_neg.mpr hx.2)]
    linarith [hx.1]
  linarith only [h x hx, hinv]



end ContourAll

section Middle



private theorem ratio_t {a t T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (hT : 0 < T) (hTt : T ≤ t) : t / (a ^ 2 + t ^ 2) ≤ T / (a ^ 2 + T ^ 2) := by
  have ht := hT.trans_le hTt
  have hsq : 0 ≤ t * T - a ^ 2 := by
    have h₁ : a * a ≤ T * T := mul_le_mul haT haT ha hT.le
    have h₂ : T * T ≤ t * T := mul_le_mul_of_nonneg_right hTt hT.le
    nlinarith only [h₁, h₂]
  apply (div_le_div_iff₀ (by positivity : 0 < a ^ 2 + t ^ 2)
    (by positivity : 0 < a ^ 2 + T ^ 2)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hTt) hsq]

private theorem ratio_small {a t : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (ht : 3 / 2 ≤ t) : (1 + a) * (t / (a ^ 2 + t ^ 2)) ≤ 15 / 16 := by
  have hm := ratio_t ha₀ (show a ≤ 3 / 2 by linarith) (by norm_num) ht
  refine (mul_le_mul_of_nonneg_left hm (by linarith)).trans ?_
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < a ^ 2 + (3 / 2 : ℝ) ^ 2)).2
  nlinarith only [sq_nonneg (a - 4 / 5)]

private theorem ratio_large {a t T : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hT : 2 ≤ T) (ht : T ≤ t) :
    (1 + a) * (t / (a ^ 2 + t ^ 2)) ≤ 2 * T / (1 + T ^ 2) := by
  have hTp : 0 < T := by linarith
  have hT₂ : 4 ≤ T ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) hTp.le]
  have hr := ratio_t ha₀ (show a ≤ T by linarith) hTp ht
  refine (mul_le_mul_of_nonneg_left hr (by linarith)).trans ?_
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity : 0 < a ^ 2 + T ^ 2)
    (by positivity : 0 < 1 + T ^ 2)).2
  have h := mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ T ^ 2 - 2 * a - 1 by linarith)
  nlinarith only [mul_nonneg hTp.le h]

private theorem cos_sin_lower (u v θ M N K : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hK : 0 ≤ K) (hu : 0 ≤ u) (hu' : u ≤ M) (hv : 0 ≤ -v) (hv' : -v ≤ N)
    (hK' : M ^ 2 + N ^ 2 ≤ K ^ 2) : -K ≤ u * Real.cos θ + v * Real.sin θ := by
  let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  let e : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hzs : ‖z‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, Complex.mul_re, Complex.mul_im]
    ring
  have he : ‖e‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re]
  have hre : (z * e).re = u * Real.cos θ + v * Real.sin θ := by
    simp [z, e, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  have hs₁ := (sq_le_sq₀ hu hM).2 hu'
  have hs₂ := (sq_le_sq₀ hv hN).2 hv'
  have hz : ‖z‖ ≤ K := (sq_le_sq₀ (norm_nonneg _) hK).1 (by
    rw [hzs]
    nlinarith only [hs₁, hs₂, hK'])
  have hlo := (neg_le_neg (Complex.abs_re_le_norm (z * e))).trans (neg_abs_le (z * e).re)
  rw [norm_mul, he, mul_one, hre] at hlo
  exact (neg_le_neg hz).trans hlo

private theorem middle_real {x t w R : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ht₀ : 3 / 2 ≤ t) (ht₁ : t ≤ 7) (hw₀ : 1 / 2 ≤ w) (hw₁ : w ≤ (1 + (1 - x)) / 2)
    (hR₂ : t ≤ 2 → R ≤ 9 / 320) (hR₃ : t ≤ 3 → R ≤ 221 / 4096)
    (hR₅ : t ≤ 5 → R ≤ 231 / 1280) (hR₇ : R ≤ 399091 / 960000) :
    let a := 1 - x
    let A := 1 / 2 + x / 24 - 2 * (a / (a ^ 2 + t ^ 2))
    let B := t / 24 - 2 * (t / (a ^ 2 + t ^ 2))
    let θ := t * Real.log 2
    0 < 1 + (w * A) * Real.cos θ + (w * B) * Real.sin θ - R := by
  dsimp only
  let a := 1 - x
  let D := a ^ 2 + t ^ 2
  let A := 1 / 2 + x / 24 - 2 * (a / D)
  let B := t / 24 - 2 * (t / D)
  let θ := t * Real.log 2
  change 0 < 1 + (w * A) * Real.cos θ + (w * B) * Real.sin θ - R
  have ha₀ : 0 ≤ a := by dsimp [a]; linarith
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith
  have ht : 0 < t := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hw : 0 ≤ w := by linarith
  have hwle : w ≤ 1 := by linarith
  have hAmax : A ≤ 13 / 24 := by dsimp [A]; linarith [div_nonneg ha₀ hD.le]
  have hU : w * A ≤ 13 / 24 := by
    calc
      w * A ≤ w * (13 / 24) := mul_le_mul_of_nonneg_left hAmax hw
      _ ≤ _ := by linarith
  have hAmin (h₂ : 2 ≤ t) : 0 ≤ A := by
    have hs : 4 ≤ t ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) ht.le, h₂]
    have hr : a / D ≤ 1 / 5 := by
      apply (div_le_iff₀ hD).2
      dsimp [D]
      nlinarith only [hs, mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ 4 - a by linarith)]
    dsimp [A]
    linarith
  have hBnonpos (h₅ : t ≤ 5) : B ≤ 0 := by
    have hDs : D ≤ 48 := by
      dsimp [D]
      nlinarith only [mul_nonneg ha₀ (sub_nonneg.mpr ha₁), ha₁,
        mul_nonneg ht.le (sub_nonneg.mpr h₅), h₅]
    have h := div_le_div_of_nonneg_left ht.le hD hDs
    dsimp [B]
    linarith
  have hBN : w * (-B) ≤ (1 + a) * (t / D) - t / 48 := by
    have hW : 2 * w ≤ 1 + a := by linarith
    have h₁ := mul_le_mul_of_nonneg_right hW (div_nonneg ht.le hD.le)
    have h₂ := mul_le_mul_of_nonneg_right hw₀ (show 0 ≤ t / 24 by positivity)
    dsimp [B] at *
    nlinarith only [h₁, h₂]
  have hlog₀ : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog₁ : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hθ₀ : 0 ≤ θ := mul_nonneg ht.le (by linarith)
  have hθlo : t * (2 / 3) ≤ θ := mul_le_mul_of_nonneg_left hlog₀ ht.le
  have hθhi : θ ≤ t * (3 / 4) := mul_le_mul_of_nonneg_left hlog₁ ht.le
  by_cases h₂ : t ≤ 2
  · have hAs : -(3 / 26) ≤ A := by
      have htq : (3 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by
        exact (sq_le_sq₀ (by norm_num) ht.le).2 ht₀
      have hr : a / D ≤ 4 / 13 := by
        apply (div_le_iff₀ hD).2
        dsimp [D]
        nlinarith only [htq, mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ 9 - 4 * a by linarith)]
      dsimp [A]
      linarith
    have hWs : -(3 / 26) ≤ w * A := by
      calc
        -(3 / 26) ≤ w * (-(3 / 26)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hAs hw
    have hθ₂ : θ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hc₀ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (show -(Real.pi / 2) ≤ θ by linarith [Real.pi_pos]) hθ₂
    have hs₀ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith [Real.pi_pos])
    have hc : Real.cos θ ≤ 5 / 9 :=
      (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_pos])
        (by linarith)).trans Real.cos_one_le
    have hAc : -(5 / 78) ≤ (w * A) * Real.cos θ := by
      calc
        -(5 / 78) = (-(3 / 26)) * (5 / 9) := by norm_num
        _ ≤ (-(3 / 26)) * Real.cos θ := mul_le_mul_of_nonpos_left hc (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right hWs hc₀
    have hWb : -(29 / 32) ≤ w * B := by
      have hr := ratio_small ha₀ ha₁ ht₀
      change (1 + a) * (t / D) ≤ 15 / 16 at hr
      linarith only [hBN, hr, ht₀]
    have hBc : -(29 / 32) ≤ (w * B) * Real.sin θ := by
      calc
        -(29 / 32) = (-(29 / 32)) * 1 := by ring
        _ ≤ (-(29 / 32)) * Real.sin θ :=
          mul_le_mul_of_nonpos_left (Real.sin_le_one _) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right hWb hs₀
    linarith only [hAc, hBc, hR₂ h₂]
  have ht₂ : 2 ≤ t := le_of_not_ge h₂
  have hU₀ : 0 ≤ w * A := mul_nonneg hw (hAmin ht₂)
  by_cases h₃ : t ≤ 3
  · have hr := ratio_large ha₀ ha₁ (le_refl (2 : ℝ)) ht₂
    change (1 + a) * (t / D) ≤ 2 * 2 / (1 + 2 ^ 2) at hr
    have hV : -(w * B) ≤ 91 / 120 := by linarith only [hBN, hr, ht₂]
    have hV₀ : 0 ≤ -(w * B) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hw (hBnonpos (by linarith)))
    have h := cos_sin_lower (w * A) (w * B) θ (13 / 24) (91 / 120) (15 / 16)
      (by norm_num) (by norm_num) (by norm_num) hU₀ hU hV₀ hV (by norm_num)
    linarith only [h, hR₃ h₃]
  have ht₃ : 3 ≤ t := le_of_not_ge h₃
  by_cases h₅ : t ≤ 5
  · have hr := ratio_large ha₀ ha₁ (show (2 : ℝ) ≤ 3 by norm_num) ht₃
    change (1 + a) * (t / D) ≤ 2 * 3 / (1 + 3 ^ 2) at hr
    have hV : -(w * B) ≤ 3 / 5 := by linarith only [hBN, hr, ht.le]
    have hV₀ : 0 ≤ -(w * B) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hw (hBnonpos h₅))
    have h := cos_sin_lower (w * A) (w * B) θ (13 / 24) (3 / 5) (13 / 16)
      (by norm_num) (by norm_num) (by norm_num) hU₀ hU hV₀ hV (by norm_num)
    linarith only [h, hR₅ h₅]
  have ht₅ : 5 ≤ t := le_of_not_ge h₅
  have hθπ : Real.pi ≤ θ := by linarith [Real.pi_lt_d2]
  have hθ₂π : θ ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hs₁ : Real.sin θ ≤ 0 := by
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ - Real.pi by linarith)
      (show θ - Real.pi ≤ Real.pi by linarith)
    rwa [Real.sin_sub_pi, neg_nonneg] at hs
  have hDs : D ≤ 50 := by
    dsimp [D]
    nlinarith only [mul_nonneg ha₀ (sub_nonneg.mpr ha₁), ha₁,
      mul_nonneg ht.le (sub_nonneg.mpr ht₁), ht₁]
  have hBs : B ≤ 7 / 600 := by
    have h := div_le_div_of_nonneg_left ht.le hD hDs
    dsimp [B]
    linarith
  have hV : w * B ≤ 7 / 600 := by
    calc
      w * B ≤ w * (7 / 600) := mul_le_mul_of_nonneg_left hBs hw
      _ ≤ _ := by linarith
  have hAc : -(13 / 24) ≤ (w * A) * Real.cos θ := by
    calc
      -(13 / 24) ≤ -(w * A) := neg_le_neg hU
      _ = (w * A) * (-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) hU₀
  have hBc : -(7 / 600) ≤ (w * B) * Real.sin θ := by
    calc
      -(7 / 600) = (7 / 600) * (-1) := by norm_num
      _ ≤ (7 / 600) * Real.sin θ := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin _) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonpos_right hV hs₁
  linarith only [hAc, hBc, hR₇]


private theorem middle_norm_cap (x t T j M : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ T) (hj : 0 ≤ j) (hM : 0 ≤ M)
    (hbound : (1 + j) ^ 2 + T ^ 2 ≤ M ^ 2) :
    ‖(x : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)‖ ≤ M := by
  apply (sq_le_sq₀ (norm_nonneg _) hM).1
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, ← pow_two]
  have h₁ := (sq_le_sq₀ (show 0 ≤ x + j by linarith) (show 0 ≤ 1 + j by linarith)).2
    (show x + j ≤ 1 + j by linarith)
  have h₂ := (sq_le_sq₀ ht₀ (ht₀.trans ht₁)).2 ht₁
  linarith only [h₁, h₂, hbound]

private theorem middle_error_cap (x t T m₀ m₁ m₂ : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ T) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (h₀ : 1 + T ^ 2 ≤ m₀ ^ 2) (h₁ : 4 + T ^ 2 ≤ m₁ ^ 2) (h₂ : 9 + T ^ 2 ≤ m₂ ^ 2) :
    let s := (x : ℂ) + (t : ℂ) * Complex.I
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * (2 : ℝ) ^ (-x - 2) / (120 * (x + 2)) ≤ m₀ * m₁ * m₂ / 960 := by
  let s := (x : ℂ) + (t : ℂ) * Complex.I
  change ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * (2 : ℝ) ^ (-x - 2) / (120 * (x + 2)) ≤ _
  have hn₀ : ‖s‖ ≤ m₀ := by
    simpa [s] using middle_norm_cap x t T 0 m₀ hx₀ hx₁ ht₀ ht₁ (by norm_num) hm₀ (by norm_num; exact h₀)
  have hn₁ : ‖s + 1‖ ≤ m₁ := by
    simpa [s] using middle_norm_cap x t T 1 m₁ hx₀ hx₁ ht₀ ht₁ (by norm_num) hm₁ (by norm_num; exact h₁)
  have hn₂ : ‖s + 2‖ ≤ m₂ := by
    simpa [s] using middle_norm_cap x t T 2 m₂ hx₀ hx₁ ht₀ ht₁ (by norm_num) hm₂ (by norm_num; exact h₂)
  have hw : (2 : ℝ) ^ (-x - 2) ≤ 1 / 4 := by
    have hh : (2 : ℝ) ^ (-x - 2) ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show -x - 2 ≤ -2 by linarith)
    have hh' : (2 : ℝ) ^ (-x - 2) ≤ ((2 : ℝ) ^ 2)⁻¹ := by
      simpa [Real.rpow_neg_ofNat] using hh
    norm_num at hh'
    exact hh'
  have hm : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ m₀ * m₁ * m₂ :=
    mul_le_mul (mul_le_mul hn₀ hn₁ (norm_nonneg _) hm₀) hn₂ (norm_nonneg _) (mul_nonneg hm₀ hm₁)
  calc
    _ ≤ (m₀ * m₁ * m₂ * (1 / 4)) / (120 * (x + 2)) :=
      div_le_div_of_nonneg_right (mul_le_mul hm hw (by positivity) (by positivity)) (by positivity)
    _ ≤ (m₀ * m₁ * m₂ * (1 / 4)) / 240 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = m₀ * m₁ * m₂ / 960 := by ring

theorem middle_height_positive_of_em {x t : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (ht₀ : 3 / 2 ≤ t) (ht₁ : t ≤ 7)
    (h : let s := (x : ℂ) + (t : ℂ) * Complex.I
         ‖riemannZeta s - (1 + (2 : ℂ) ^ (1 - s) / (s - 1) + (2 : ℂ) ^ (-s) / 2
             + s * (2 : ℂ) ^ (-s - 1) / 12)‖
           ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * (2 : ℝ) ^ (-x - 2) / (120 * (x + 2))) :
    0 < (riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)).re := by
  let s : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
  let F : ℂ := 1 + (2 : ℂ) ^ (1 - s) / (s - 1) + (2 : ℂ) ^ (-s) / 2 + s * (2 : ℂ) ^ (-s - 1) / 12
  let w : ℝ := (2 : ℝ) ^ (-x)
  let R : ℝ := ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * (2 : ℝ) ^ (-x - 2) / (120 * (x + 2))
  let a : ℝ := 1 - x
  let D : ℝ := a ^ 2 + t ^ 2
  let A : ℝ := 1 / 2 + x / 24 - 2 * (a / D)
  let B : ℝ := t / 24 - 2 * (t / D)
  let θ : ℝ := t * Real.log 2
  have ht : 0 ≤ t := by linarith
  have hw₀ : 1 / 2 ≤ w := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (-1 : ℝ) ≤ -x by linarith)
    simpa [w, Real.rpow_neg_one] using hh
  have hw₁ : w ≤ (1 + (1 - x)) / 2 := by
    have hh := (convexOn_rpow_left (show (0 : ℝ) < 2 by norm_num)).2
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) (sub_nonneg.mpr hx₁) hx₀ (by ring : 1 - x + x = 1)
    simp [smul_eq_mul, Real.rpow_neg_one] at hh
    linarith only [hh]
  have hR₂ (h₂ : t ≤ 2) : R ≤ 9 / 320 := by
    have H := middle_error_cap x t 2 (9 / 4) 3 4 hx₀ hx₁ ht h₂
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at H
    exact H
  have hR₃ (h₃ : t ≤ 3) : R ≤ 221 / 4096 := by
    have H := middle_error_cap x t 3 (13 / 4) (15 / 4) (17 / 4) hx₀ hx₁ ht h₃
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at H
    exact H
  have hR₅ (h₅ : t ≤ 5) : R ≤ 231 / 1280 := by
    have H := middle_error_cap x t 5 (21 / 4) (11 / 2) 6 hx₀ hx₁ ht h₅
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at H
    exact H
  have hR₇ : R ≤ 399091 / 960000 := by
    have H := middle_error_cap x t 7 (71 / 10) (73 / 10) (77 / 10) hx₀ hx₁ ht ht₁
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at H
    exact H
  have hpos : 0 < 1 + (w * A) * Real.cos θ + (w * B) * Real.sin θ - R :=
    middle_real hx₀ hx₁ ht₀ ht₁ hw₀ hw₁ hR₂ hR₃ hR₅ hR₇
  let K : ℂ := 2 / (s - 1) + (1 / 2) + s / 24
  have hF : F = 1 + (2 : ℂ) ^ (-s) * K := by
    have h₁ : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    have h₂ : (2 : ℂ) ^ (-s - 1) = (2 : ℂ) ^ (-s) * 2⁻¹ := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
    dsimp [F, K]
    rw [h₁, h₂]
    ring
  have hD : Complex.normSq (s - 1) = D := by
    simp [s, a, D, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hKr : K.re = A := by
    simp [K, A, Complex.div_re, hD, s, a, Complex.mul_re, Complex.mul_im]
    ring
  have hKi : K.im = B := by
    simp [K, B, Complex.div_im, hD, s, Complex.mul_re, Complex.mul_im]
    ring
  have hlog : Complex.log (2 : ℂ) = (Real.log (2 : ℝ) : ℂ) := by
    exact (Complex.ofReal_log (show 0 ≤ (2 : ℝ) by norm_num)).symm
  have hφr : ((Real.log (2 : ℝ) : ℂ) * -s).re = Real.log 2 * -x := by
    simp only [s, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  have hφi : ((Real.log (2 : ℝ) : ℂ) * -s).im = -θ := by
    simp only [s, θ, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  have hPr : ((2 : ℂ) ^ (-s)).re = w * Real.cos θ := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog, Complex.exp_re, hφr, hφi, Real.cos_neg]
    dsimp [w]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hPi : ((2 : ℂ) ^ (-s)).im = -(w * Real.sin θ) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog, Complex.exp_im, hφr, hφi, Real.sin_neg]
    dsimp [w]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hFre : F.re = 1 + (w * A) * Real.cos θ + (w * B) * Real.sin θ := by
    rw [hF, Complex.add_re, Complex.one_re, Complex.mul_re, hPr, hPi, hKr, hKi]
    ring
  change ‖riemannZeta s - F‖ ≤ R at h
  have hRe : F.re - R ≤ (riemannZeta s).re := by
    have hL := (neg_le_neg (Complex.abs_re_le_norm (riemannZeta s - F))).trans
      (neg_abs_le ((riemannZeta s - F).re))
    rw [Complex.sub_re] at hL
    linarith only [hL, h]
  rw [hFre] at hRe
  exact hpos.trans_le hRe



end Middle

section High


open Set MeasureTheory Filter Finset
open scoped BigOperators

noncomputable def highVertical (x t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (riemannZeta ((x : ℂ) + (u : ℂ) * Complex.I)).re

private noncomputable def highTerm (n : ℕ) (v u : ℝ) : ℂ :=
  (n : ℂ) ^ (-((v : ℂ) + (u : ℂ) * Complex.I))

private noncomputable def highWeight (n : ℕ) (v : ℝ) : ℝ := (n : ℝ) ^ (-v)

private noncomputable def highContribution (n : ℕ) (v t : ℝ) : ℝ :=
  if n = 1 then t else highWeight n v * Real.sin (t * Real.log n) / Real.log n

private noncomputable def highPolynomial (N : ℕ) (v t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N - 1), highTerm (n + 1) v t

private lemma highTerm_re {n : ℕ} (hn : 0 < n) (v u : ℝ) :
    (highTerm n v u).re = highWeight n v * Real.cos (u * Real.log n) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [highTerm, Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log, Complex.exp_re,
    highWeight, Real.rpow_def_of_pos (by exact_mod_cast hn)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [show Real.log n * -u = -(u * Real.log n) by ring, Real.cos_neg]

private lemma highTerm_im {n : ℕ} (hn : 0 < n) (v u : ℝ) :
    (highTerm n v u).im = -(highWeight n v * Real.sin (u * Real.log n)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [highTerm, Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log, Complex.exp_im,
    highWeight, Real.rpow_def_of_pos (by exact_mod_cast hn)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [show Real.log n * -u = -(u * Real.log n) by ring, Real.sin_neg, mul_neg]

private lemma highWeight_continuous {n : ℕ} (hn : 0 < n) :
    Continuous (highWeight n) := by
  have h : highWeight n = fun v => Real.exp (Real.log n * -v) := by
    ext v
    simp [highWeight, Real.rpow_def_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]
  rw [h]
  fun_prop

private lemma highTerm_norm {n : ℕ} (hn : 0 < n) (v u : ℝ) :
    ‖highTerm n v u‖ = highWeight n v := by
  simp [highTerm, highWeight, Complex.norm_natCast_cpow_of_pos hn, Complex.mul_re]

private lemma highWeight_integral {n : ℕ} (hn : 1 < n) (j b : ℝ) :
    (∫ v in j..b, highWeight n v) =
      (highWeight n j - highWeight n b) / Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hderiv (v : ℝ) :
      HasDerivAt (fun w => highWeight n w / -Real.log n) (highWeight n v) v := by
    have h := ((Real.hasDerivAt_exp (Real.log n * -v)).comp v
      ((hasDerivAt_id v).neg.const_mul (Real.log n))).div_const (-Real.log n)
    have hfn : (fun w => highWeight n w / -Real.log n) = fun w => Real.exp (Real.log n * -w) / -Real.log n := by
      ext w; simp [highWeight, Real.rpow_def_of_pos hn0]
    rw [hfn]
    exact h.congr_deriv (by
      simp only [highWeight, Real.rpow_def_of_pos hn0]
      field_simp [hlog.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hderiv v)
    ((highWeight_continuous (zero_lt_one.trans hn)).intervalIntegrable j b)]
  ring

private lemma highContribution_integral {n : ℕ} (hn : 0 < n) (v t : ℝ) :
    (∫ u in (0 : ℝ)..t, (highTerm n v u).re) = highContribution n v t := by
  simp only [highTerm_re hn]
  by_cases h1 : n = 1
  · subst n
    simp [highContribution, highWeight]
  have hn1 : 1 < n := by omega
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  have hderiv (u : ℝ) :
      HasDerivAt (fun y => highWeight n v * Real.sin (y * Real.log n) / Real.log n)
        (highWeight n v * Real.cos (u * Real.log n)) u := by
    have h := (((Real.hasDerivAt_sin (u * Real.log n)).comp u
      ((hasDerivAt_id u).mul_const (Real.log n))).const_mul (highWeight n v)).div_const
        (Real.log n)
    exact h.congr_deriv (by field_simp [hlog.ne'])
  have hcont : Continuous (fun u : ℝ => highWeight n v * Real.cos (u * Real.log n)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable 0 t)]
  simp [highContribution, h1]

private lemma highContribution_transfer {n : ℕ} (hn : 0 < n) (j t : ℝ) :
    (∫ v in j..2, (highTerm n v t).im) = highContribution n 2 t - highContribution n j t := by
  simp only [highTerm_im hn]
  by_cases h1 : n = 1
  · subst n
    simp [highContribution]
  have hn1 : 1 < n := by omega
  simp_rw [mul_comm (highWeight n _), ← neg_mul]
  rw [intervalIntegral.integral_const_mul, highWeight_integral hn1]
  simp only [highContribution, h1, if_false]
  ring

private lemma highLogTwo : (2 / 3 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma highLogThree : (1 : ℝ) ≤ Real.log 3 := by
  linarith [Real.log_three_gt_d9]

private lemma highLogFour {N : ℕ} (hN : 4 ≤ N) : (4 / 3 : ℝ) ≤ Real.log N := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4)
    (by exact_mod_cast hN : (4 : ℝ) ≤ N)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h
  linarith [highLogTwo]

private lemma highPairedWeight {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    highWeight n x + highWeight n (1 - x) ≤ 1 + (n : ℝ)⁻¹ := by
  have hc := convexOn_rpow_left (by exact_mod_cast hn : (0 : ℝ) < n)
  have h₁ := hc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
    hx.1 (sub_nonneg.mpr hx.2) (by ring : x + (1 - x) = 1)
  have h₂ := hc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
    (sub_nonneg.mpr hx.2) hx.1 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.rpow_zero,
    Real.rpow_neg_one] at h₁ h₂
  unfold highWeight
  linarith

private lemma highPairedTerm_lower {n : ℕ} (hn : 2 ≤ n) {x t B : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hB : 1 + (n : ℝ)⁻¹ ≤ B * Real.log n) :
    -B ≤ highContribution n x t + highContribution n (1 - x) t := by
  have hn1 : n ≠ 1 := by omega
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hp := highPairedWeight (show 0 < n by omega) hx
  have hnonneg : 0 ≤ highWeight n x + highWeight n (1 - x) := by
    unfold highWeight
    positivity
  have hs : -1 ≤ Real.sin (t * Real.log n) := (abs_le.mp (Real.abs_sin_le_one _)).1
  have hmul := mul_le_mul_of_nonneg_left hs hnonneg
  have hh : -(B * Real.log n) ≤
      (highWeight n x + highWeight n (1 - x)) * Real.sin (t * Real.log n) := by
    linarith
  simp only [highContribution, hn1, if_false, ← add_div, ← add_mul]
  exact (le_div_iff₀ hlog).2 (by simpa only [neg_mul] using hh)

private lemma highPairSum_lower {N : ℕ} (hN : 4 ≤ N) {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    2 * t - (9 / 4 + 4 / 3 * ((N : ℝ) - 3)) ≤
      ∑ n ∈ Finset.range (N - 1),
        (highContribution (n + 1) x t + highContribution (n + 1) (1 - x) t) := by
  let M := N - 3
  have hM : N = M + 3 := by dsimp [M]; omega
  rw [show N - 1 = M + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  have htwo := highPairedTerm_lower (n := 2) le_rfl (t := t) hx (B := 9/4) (by
    push_cast
    linarith [highLogTwo])
  have hrest : ∀ i : ℕ, -(4 / 3 : ℝ) ≤
      highWeight (i + 1 + 1 + 1) x * Real.sin (t * Real.log ↑(i + 1 + 1 + 1)) / Real.log ↑(i + 1 + 1 + 1) +
      highWeight (i + 1 + 1 + 1) (1 - x) * Real.sin (t * Real.log ↑(i + 1 + 1 + 1)) / Real.log ↑(i + 1 + 1 + 1) := by
    intro i
    have h := highPairedTerm_lower (n := i + 1 + 1 + 1) (by omega) (t := t) hx (B := 4 / 3) (by
      have hi : (3 : ℝ) ≤ ((i + 1 + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      have invL := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hi
      have logL := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hi
      rw [one_div, one_div] at invL
      linarith [highLogThree])
    simpa only [highContribution, if_neg (by omega : i + 1 + 1 + 1 ≠ 1)] using h
  have hsum := Finset.sum_le_sum (s := Finset.range M) (fun i _ => hrest i)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hm : (M : ℝ) = (N : ℝ) - 3 := by exact_mod_cast (Nat.cast_sub (show 3 ≤ N by omega) : (M : ℝ) = _)
  rw [hm] at hsum
  push_cast at hsum
  simp only [Nat.zero_add, highContribution] at *
  norm_num at htwo ⊢
  linarith

private lemma highVertical_hasSum (t : ℝ) :
    HasSum (fun k : ℕ => highContribution (k + 1) 2 t) (highVertical 2 t) := by
  have hsum : Summable (fun k : ℕ => highWeight (k + 1) 2) := by
    simpa only [highWeight] using (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1))
  have hpoint (u : ℝ) : HasSum (fun k : ℕ => (highTerm (k + 1) 2 u).re)
      (riemannZeta ((2 : ℂ) + (u : ℂ) * Complex.I)).re := by
    have hs : Summable (fun k : ℕ => highTerm (k + 1) 2 u) :=
      (hsum.congr fun k => (highTerm_norm (Nat.succ_pos k) _ _).symm).of_norm
    have ht : (∑' k : ℕ, highTerm (k + 1) 2 u) =
        riemannZeta ((2 : ℂ) + (u : ℂ) * Complex.I) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp [Complex.mul_re])]
      simp only [highTerm, Complex.cpow_neg, one_div]
      refine tsum_congr fun k => ?_
      congr 1
      push_cast
      ring
    rw [← ht]
    exact Complex.reCLM.hasSum hs.hasSum
  have hI := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := (0 : ℝ)) (b := t) (μ := (volume : Measure ℝ))
      (F := fun (k : ℕ) (u : ℝ) => (highTerm (k + 1) 2 u).re)
      (f := fun u : ℝ => (riemannZeta ((2 : ℂ) + (u : ℂ) * Complex.I)).re)
      (fun (k : ℕ) (_ : ℝ) => highWeight (k + 1) 2)
      (fun k => by
        have hc : Continuous (fun u : ℝ => (highTerm (k + 1) 2 u).re) := by
          simp only [highTerm_re (Nat.succ_pos k)]
          fun_prop
        exact hc.aestronglyMeasurable)
      (fun k => ae_of_all _ fun u _ => by
        simpa only [Real.norm_eq_abs, highTerm_norm (Nat.succ_pos k)] using
          Complex.abs_re_le_norm (highTerm (k + 1) 2 u))
      (ae_of_all _ fun _ _ => hsum)
      intervalIntegrable_const
      (ae_of_all _ fun u _ => hpoint u)
  simp only [highContribution_integral (Nat.succ_pos _)] at hI
  exact hI

private lemma highVertical_remainder {N : ℕ} (hN : 4 ≤ N) (t : ℝ) :
    |highVertical 2 t - ∑ k ∈ Finset.range (N - 1), highContribution (k + 1) 2 t| ≤ 1 / 4 := by
  let f := fun k : ℕ => highContribution (k + 1) 2 t
  have hs := highVertical_hasSum t
  have hsum : highVertical 2 t = (∑ k ∈ Finset.range (N - 1), f k) +
      ∑' k : ℕ, f (k + (N - 1)) :=
    hs.tsum_eq.symm.trans (hs.summable.sum_add_tsum_nat_add (N - 1)).symm
  rw [hsum, add_sub_cancel_left, ← Real.norm_eq_abs]
  let g := fun k : ℕ => highWeight (k + (N - 1) + 1) 2 / Real.log N
  have hlogN := highLogFour hN
  have hg_le (k : ℕ) : ‖f (k + (N - 1))‖ ≤ g k := by
    let n := k + (N - 1) + 1
    have hn : N ≤ n := by dsimp [n]; omega
    have hn1 : n ≠ 1 := by omega
    have hlog : Real.log N ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn)
    have hlog' : 0 < Real.log N := by linarith
    have hlog'' : 0 < Real.log n := hlog'.trans_le hlog
    have hw : 0 ≤ highWeight n 2 := by unfold highWeight; positivity
    change ‖highContribution n 2 t‖ ≤ highWeight n 2 / Real.log N
    simp only [highContribution, hn1, if_false, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg hw, abs_of_pos hlog'']
    calc
      _ ≤ highWeight n 2 * 1 / Real.log n := by
        gcongr
        exact Real.abs_sin_le_one _
      _ ≤ _ := by rw [mul_one]; gcongr
  have hs0 : Summable (fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.2 (by norm_num)
  have hgs : Summable g := by
    have h := (summable_nat_add_iff (N - 1 + 1)).2 hs0
    simpa [g, highWeight, Nat.add_assoc] using h.div_const (Real.log N)
  have hbound : ∑' k : ℕ, g k ≤ 1 / 4 := by
    have hnR : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
    have hf_anti : AntitoneOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ici ((N - 1 : ℕ) : ℝ)) := by
      intro a ha b hb hab
      exact Real.rpow_le_rpow_of_nonpos (hnR.trans_le ha) hab (by norm_num)
    have hle := AntitoneOn.tsum_comp_add_le_integral (N - 1) hf_anti
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hnR)
      (fun u hu => Real.rpow_nonneg (hnR.trans hu).le _)
    rw [integral_Ioi_rpow_of_lt (by norm_num) hnR] at hle
    have hn3 : (3 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N - 1 by omega)
    have hraw : ∑' (k : ℕ), highWeight (k + (N - 1) + 1) 2 ≤ (1 : ℝ) / 3 := by
      apply hle.trans
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      simp only [div_neg, div_one, neg_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hn3
    change (∑' k : ℕ, highWeight (k + (N - 1) + 1) 2 / Real.log N) ≤ _
    rw [tsum_div_const]
    apply (div_le_iff₀ (show 0 < Real.log N by linarith)).2
    linarith
  refine (norm_tsum_le_tsum_norm (hgs.of_nonneg_of_le (fun _ => norm_nonneg _) hg_le)).trans ?_
  exact (Summable.tsum_le_tsum hg_le
    (hgs.of_nonneg_of_le (fun _ => norm_nonneg _) hg_le) hgs).trans hbound

private lemma highPolynomial_integral (N : ℕ) (j t : ℝ) :
    (∫ v in j..2, (highPolynomial N v t).im) =
      ∑ k ∈ Finset.range (N - 1), (highContribution (k + 1) 2 t -
        highContribution (k + 1) j t) := by
  simp only [highPolynomial, Complex.im_sum]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => highContribution_transfer (Nat.succ_pos k) j t
  · intro k _
    have hc : Continuous (fun v : ℝ => -(highWeight (k + 1) v * Real.sin (t * Real.log ((k + 1 : ℕ) : ℝ)))) :=
      ((highWeight_continuous (Nat.succ_pos k)).mul continuous_const).neg
    simpa only [highTerm_im (Nat.succ_pos k)] using hc.intervalIntegrable (μ := volume) j 2

private lemma highHorizontal_bound {N : ℕ} (hN : 0 < N) {j t : ℝ} (ht : 0 < t)
    (hj : j ∈ Ioc (0 : ℝ) 2)
    (hem : ∀ v ∈ Ioc (0 : ℝ) 2,
      ‖riemannZeta ((v : ℂ) + (t : ℂ) * Complex.I) - highPolynomial N v t‖ ≤
        highWeight N v * ((41 + t) / 30)) :
    (∫ v in j..2, (riemannZeta ((v : ℂ) + (t : ℂ) * Complex.I)).im) -
        (∫ v in j..2, (highPolynomial N v t).im) ≤
      ((41 + t) / 30) * (∫ v in j..2, highWeight N v) := by
  let z := fun v : ℝ => ((v : ℂ) + (t : ℂ) * Complex.I)
  have hz (v : ℝ) : z v ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [z, Complex.mul_im] at him
    exact ht.ne' him
  have hzcont : Continuous z := by dsimp [z]; fun_prop
  have hcont : Continuous (fun v : ℝ => (riemannZeta (z v)).im) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact Complex.continuous_im.continuousAt.comp
      ((differentiableAt_riemannZeta (hz v)).continuousAt.comp hzcont.continuousAt)
  have hpoly : Continuous (fun v : ℝ => (highPolynomial N v t).im) := by
    simp only [highPolynomial, Complex.im_sum]
    refine continuous_finsetSum _ fun k _ => ?_
    simp only [highTerm_im (Nat.succ_pos k)]
    exact ((highWeight_continuous (Nat.succ_pos k)).mul continuous_const).neg
  rw [← intervalIntegral.integral_sub (hcont.intervalIntegrable j 2) (hpoly.intervalIntegrable j 2),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hj.2 ((hcont.sub hpoly).intervalIntegrable j 2)
    ((continuous_const.mul (highWeight_continuous hN)).intervalIntegrable j 2)
  intro v hv
  have hb := hem v ⟨hj.1.trans_le hv.1, hv.2⟩
  calc
    _ = (riemannZeta (z v) - highPolynomial N v t).im := (Complex.sub_im _ _).symm
    _ ≤ ‖riemannZeta (z v) - highPolynomial N v t‖ := Complex.im_le_norm _
    _ ≤ _ := by simpa [z, mul_comm] using hb

theorem large_height_positive_of_em (x t : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (ht : 7 ≤ t)
    (htransfer : ∀ j ∈ Ioo (0 : ℝ) 1, highVertical j t = highVertical 2 t -
      (∫ v in j..2, (riemannZeta ((v : ℂ) + (t : ℂ) * Complex.I)).im) - Real.pi)
    (hem : ∀ v ∈ Ioc (0 : ℝ) 2,
      ‖riemannZeta ((v : ℂ) + (t : ℂ) * Complex.I) -
        (∑ n ∈ Finset.range (⌈t / 2⌉₊ - 1), ((n + 1 : ℕ) : ℂ) ^
          (-((v : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
        (⌈t / 2⌉₊ : ℝ) ^ (-v) * ((41 + t) / 30)) :
    0 < highVertical x t + highVertical (1 - x) t := by
  let N := ⌈t / 2⌉₊
  have ht0 : 0 < t := by linarith
  have hNlo : t / 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ t / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hN : 4 ≤ N := by
    by_contra! h
    have h' : (N : ℝ) ≤ 3 := by exact_mod_cast (show N ≤ 3 by omega)
    linarith
  have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hmain (j : ℝ) (hj : j ∈ Ioo (0 : ℝ) 1) :
      (∑ k ∈ Finset.range (N - 1), highContribution (k + 1) j t) - 1/4 -
          ((41 + t) / 30) * (∫ v in j..2, highWeight N v) - Real.pi ≤ highVertical j t := by
    have hj2 : j ∈ Ioc (0 : ℝ) 2 := ⟨hj.1, by linarith [hj.2]⟩
    have hv := (abs_le.mp (highVertical_remainder hN t)).1
    have hh := highHorizontal_bound (show 0 < N by omega) ht0 hj2
      (by simpa only [highWeight, highPolynomial, highTerm] using hem)
    rw [highPolynomial_integral, Finset.sum_sub_distrib] at hh
    rw [htransfer j hj]
    linarith
  have hpair :
      (∫ v in x..2, highWeight N v) + (∫ v in (1 - x)..2, highWeight N v) ≤ 1 := by
    rw [highWeight_integral (show 1 < N by omega), highWeight_integral (show 1 < N by omega),
      ← add_div]
    have hlog := highLogFour hN
    apply (div_le_iff₀ (show 0 < Real.log N by linarith)).2
    have hw := highPairedWeight (show 0 < N by omega) ⟨hx.1.le, hx.2.le⟩
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by exact_mod_cast hN : (4 : ℝ) ≤ N)
    simp only [one_div] at hi
    have hnonneg : 0 ≤ highWeight N 2 := by unfold highWeight; positivity
    linarith
  have hsum := highPairSum_lower hN (t := t) ⟨hx.1.le, hx.2.le⟩
  rw [Finset.sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hpair (show 0 ≤ (41 + t) / 30 by positivity)
  have hxlo := hmain x hx
  have hylo := hmain (1 - x) hx'
  linarith [Real.pi_lt_d2]




theorem high_em_compensated (t : ℝ) (ht : 7 ≤ t)
    (hraw : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      ‖riemannZeta s - ((∑ n ∈ Finset.range (N - 1), ((n + 1 : ℕ) : ℂ) ^ (-s)) +
        (N : ℂ) ^ (1 - s) / (s - 1) + (N : ℂ) ^ (-s) / 2 +
          s * (N : ℂ) ^ (-s - 1) / 12)‖ ≤
        ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * (N : ℝ) ^ (-s.re - 2) / (120 * (s.re + 2))) :
    ∀ v ∈ Ioc (0 : ℝ) 2,
      ‖riemannZeta ((v : ℂ) + (t : ℂ) * Complex.I) -
        (∑ n ∈ Finset.range (⌈t / 2⌉₊ - 1), ((n + 1 : ℕ) : ℂ) ^
          (-((v : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
        (⌈t / 2⌉₊ : ℝ) ^ (-v) * ((41 + t) / 30) := by
  intro v hv
  let N := ⌈t / 2⌉₊
  let s := ((v : ℂ) + (t : ℂ) * Complex.I)
  let w := (N : ℝ) ^ (-v)
  let P := ∑ n ∈ Finset.range (N - 1), ((n + 1 : ℕ) : ℂ) ^ (-s)
  let A := (N : ℂ) ^ (1 - s) / (s - 1)
  let B := (N : ℂ) ^ (-s) / 2
  let C := s * (N : ℂ) ^ (-s - 1) / 12
  change ‖riemannZeta s - P‖ ≤ w * ((41 + t) / 30)
  have ht0 : 0 < t := by linarith
  have hNlo : t / 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ t / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hN : 1 ≤ N := by
    by_contra! h
    have h' : (N : ℝ) = 0 := by exact_mod_cast (show N = 0 by omega)
    linarith
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hrs : s.re = v := by simp [s, Complex.mul_re]
  have his : s.im = t := by simp [s, Complex.mul_im]
  have hs1 : s ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    simp [his] at h'
    exact ht0.ne' h'
  have hsN : t ≤ ‖s - 1‖ := by simpa [Complex.sub_im, his] using Complex.im_le_norm (s - 1)
  have hnorm (k : ℝ) (hk : k ∈ Icc (0 : ℝ) 2) : ‖s + (k : ℂ)‖ ≤ 6 * t / 5 := by
    have hv_k : 0 ≤ v + k := by linarith [hv.1, hk.1]
    have hv_k4 : v + k ≤ 4 := by linarith [hv.2, hk.2]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 6 * t / 5)).1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, hrs, his, Complex.ofReal_re, Complex.ofReal_im,
      add_zero, ← sq]
    have hVk : (v + k)^2 ≤ 4^2 :=
      (sq_le_sq₀ hv_k (by norm_num)).2 hv_k4
    have hT : (7 : ℝ)^2 ≤ t^2 := (sq_le_sq₀ (by norm_num) ht0.le).2 ht
    nlinarith
  have hs0 : ‖s‖ ≤ 6 * t / 5 := by simpa using hnorm 0 ⟨le_rfl, by norm_num⟩
  have hs1' : ‖s + 1‖ ≤ 6 * t / 5 := by simpa using hnorm 1 ⟨by norm_num, by norm_num⟩
  have hs2 : ‖s + 2‖ ≤ 6 * t / 5 := by simpa using hnorm 2 ⟨by norm_num, le_rfl⟩
  have hA : ‖A‖ ≤ w * (2 / 3) := by
    simp only [A, norm_div, Complex.norm_natCast_cpow_of_pos hN, Complex.sub_re, Complex.one_re, hrs]
    rw [show 1 - v = -v + 1 by ring, Real.rpow_add hNr, Real.rpow_one, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hw
    apply (div_le_iff₀ (ht0.trans_le hsN)).2
    linarith
  have hB : ‖B‖ = w * (1 / 2) := by
    simp [B, w, Complex.norm_natCast_cpow_of_pos hN, hrs, div_eq_mul_inv]
  have hC : ‖C‖ ≤ w * (1 / 5) := by
    simp only [C, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hN,
      Complex.sub_re, Complex.neg_re, Complex.one_re, hrs]
    rw [sub_eq_add_neg, Real.rpow_add hNr, Real.rpow_neg_one]
    norm_num
    have hAlgebra :
        ‖s‖ * ((N : ℝ) ^ (-v) * (N : ℝ)⁻¹) / 12 =
          w * (‖s‖ / (12 * N)) := by dsimp [w]; field_simp
    rw [hAlgebra]
    apply mul_le_mul_of_nonneg_left _ hw
    apply (div_le_iff₀ (by positivity : 0 < 12 * (N : ℝ))).2
    linarith
  have hE := hraw N hN s (by simpa [hrs] using hv.1) hs1
  change ‖riemannZeta s - (P + A + B + C)‖ ≤ _ at hE
  have hE' : ‖riemannZeta s - (P + A + B + C)‖ ≤ w * (t / 30) := by
    apply hE.trans
    rw [hrs, sub_eq_add_neg, Real.rpow_add hNr]
    have hN2 : (t / 2)^2 ≤ (N : ℝ)^2 := (sq_le_sq₀ (by positivity) hNr.le).2 hNlo
    have hpow : (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ)^2)⁻¹ := by
      rw [Real.rpow_neg hNr.le]
      norm_cast
    rw [hpow]
    have hp :
        ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ((N : ℝ) ^ (-v) * ((N : ℝ)^2)⁻¹) /
          (120 * (v + 2)) =
        w * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ / (120 * (v + 2) * (N : ℝ)^2)) := by
      dsimp [w]
      field_simp [ne_of_gt (show 0 < v + 2 by linarith [hv.1])]
    rw [hp]
    apply mul_le_mul_of_nonneg_left _ hw
    have hv2 : 0 < v + 2 := by linarith [hv.1]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ (6 * t / 5)^3 := by
        rw [pow_succ, pow_two]
        gcongr
      _ ≤ t / 30 * (120 * (2 : ℝ) * (t / 2)^2) := by
        nlinarith [show 0 ≤ t^3 by positivity]
      _ ≤ _ := by gcongr; linarith [hv.1]
  rw [show riemannZeta s - P = riemannZeta s - (P + A + B + C) + A + B + C by ring]
  have h1 := norm_add_le (riemannZeta s - (P + A + B + C)) A
  have h2 := norm_add_le (riemannZeta s - (P + A + B + C) + A) B
  have h3 := norm_add_le (riemannZeta s - (P + A + B + C) + A + B) C
  linarith [hE', hA, hB, hC, h1, h2, h3]

end High

section FinalGlue

open Set MeasureTheory
open scoped Topology ComplexConjugate

private lemma low_regular_bound (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (3 / 2)) :
    (riemannZeta₀ (heightPoint z u)).re ≤ 2 / 3 := by
  let s := heightPoint z u
  have hsre : s.re = z := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have hre : s.re = (1 : ℂ).re := congrArg Complex.re h
    rw [hsre, Complex.one_re] at hre
    linarith [hz.2]
  have hbound := em_bound 1 (le_refl 1) s (by rw [hsre]; exact hz.1) hs1
  have hem1 : emMain 1 s = (s - 1)⁻¹ + (1 / 2 + s / 12) := by
    simp only [emMain, Nat.sub_self, Finset.range_zero, Finset.sum_empty, Nat.cast_one,
      Complex.one_cpow, zero_add, one_div]
    ring
  have hdiff : riemannZeta s - emMain 1 s = riemannZeta₀ s - (1 / 2 + s / 12) := by
    rw [hem1, riemannZeta_eq_inv_sub_add hs1]
    ring
  rw [hdiff, hsre] at hbound
  exact low_regular_bound_from_error z u hz hu (by simpa [s] using hbound)

private lemma middle_zeta_re_pos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc (3 / 2 : ℝ) 7) :
    0 < (riemannZeta (heightPoint x t)).re := by
  let s := heightPoint x t
  have hsre : s.re = x := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have hre : s.re = (1 : ℂ).re := congrArg Complex.re h
    rw [hsre, Complex.one_re] at hre
    linarith [hx.2]
  have hbound := em_bound 2 (by norm_num) s (by rw [hsre]; exact hx.1) hs1
  have hem2 : emMain 2 s =
      1 + (2 : ℂ) ^ (1 - s) / (s - 1) + (2 : ℂ) ^ (-s) / 2 + s * (2 : ℂ) ^ (-s - 1) / 12 := by
    simp only [emMain, show 2 - 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton,
      zero_add, Nat.cast_one, Complex.one_cpow, Nat.cast_ofNat]
  rw [hem2, hsre] at hbound
  exact middle_height_positive_of_em hx.1.le hx.2.le ht.1 ht.2 (by simpa [s, heightPoint] using hbound)

private lemma segmentZeta_ne_zero_of_gt_half_nonneg {x t : ℝ}
    (hx : x ∈ Ioo (1 / 2 : ℝ) 1) (ht : 0 ≤ t) :
    segmentZeta (heightPoint x t) ≠ 0 := by
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hlow : ∀ z ∈ Ioo (0 : ℝ) 1, (riemannZeta₀ (z : ℂ)).re ≤ 2 / 3 := by
      intro z hz
      simpa [heightPoint_zero] using low_regular_bound z hz 0 ⟨le_refl 0, by norm_num⟩
    have hre : 0 < (segmentZeta (heightPoint x 0)).re := by
      rw [heightPoint_zero]
      unfold segmentZeta
      have hcont : ContinuousOn
          (fun u : ℝ => ((1 - 2 * (x : ℂ)) * riemannZeta ((x : ℂ) + (u : ℂ) * (1 - 2 * (x : ℂ)))).re)
          (Icc 0 1) := by
        intro u hu
        let y : ℝ := x + u * (1 - 2 * x)
        have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2, hu.1, hu.2], by nlinarith [hx.1, hx.2, hu.1, hu.2]⟩
        have hy1 : (y : ℂ) ≠ 1 := fun he => hy.2.ne (by exact_mod_cast he)
        have hcy : Continuous (fun v : ℝ => (x : ℂ) + (v : ℂ) * (1 - 2 * (x : ℂ))) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hcomp : ContinuousAt (fun v : ℝ => ((1 - 2 * (x : ℂ)) * riemannZeta ((x : ℂ) + (v : ℂ) * (1 - 2 * (x : ℂ)))).re) u := by
          refine Complex.continuous_re.continuousAt.comp ?_
          refine continuousAt_const.mul ?_
          exact ContinuousAt.comp (f := fun v : ℝ => (x : ℂ) + (v : ℂ) * (1 - 2 * (x : ℂ)))
            (differentiableAt_riemannZeta (by simpa [y] using hy1)).continuousAt hcy.continuousAt
        exact hcomp.continuousWithinAt
      have hint : IntervalIntegrable
          (fun u : ℝ => (1 - 2 * (x : ℂ)) * riemannZeta ((x : ℂ) + (u : ℂ) * (1 - 2 * (x : ℂ))))
          volume 0 1 := by
        apply ContinuousOn.intervalIntegrable
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        let y : ℝ := x + u * (1 - 2 * x)
        have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2, hu.1, hu.2], by nlinarith [hx.1, hx.2, hu.1, hu.2]⟩
        have hy1 : (y : ℂ) ≠ 1 := fun he => hy.2.ne (by exact_mod_cast he)
        have hcy : Continuous (fun v : ℝ => (x : ℂ) + (v : ℂ) * (1 - 2 * (x : ℂ))) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hcomp : ContinuousAt (fun v : ℝ => (1 - 2 * (x : ℂ)) * riemannZeta ((x : ℂ) + (v : ℂ) * (1 - 2 * (x : ℂ)))) u :=
          continuousAt_const.mul (ContinuousAt.comp (f := fun v : ℝ => (x : ℂ) + (v : ℂ) * (1 - 2 * (x : ℂ)))
            (differentiableAt_riemannZeta (by simpa [y] using hy1)).continuousAt hcy.continuousAt)
        exact hcomp.continuousWithinAt
      have hre_int := intervalIntegral.intervalIntegral_re hint
      simp only [RCLike.re_to_complex] at hre_int
      rw [← hre_int]
      have hpos_pt : ∀ u ∈ Icc (0 : ℝ) 1,
          0 < ((1 - 2 * (x : ℂ)) * riemannZeta ((x : ℂ) + (u : ℂ) * (1 - 2 * (x : ℂ)))).re := by
        intro u hu
        let y : ℝ := x + u * (1 - 2 * x)
        have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2, hu.1, hu.2], by nlinarith [hx.1, hx.2, hu.1, hu.2]⟩
        have hneg := zeta_real_negative_of_bound hlow y hy
        have heq : (1 - 2 * (x : ℂ)) * riemannZeta ((x : ℂ) + (u : ℂ) * (1 - 2 * (x : ℂ))) =
            ((1 - 2 * x : ℝ) : ℂ) * riemannZeta (y : ℂ) := by
          dsimp [y]
          push_cast
          ring
        rw [heq, Complex.re_ofReal_mul]
        exact mul_pos_of_neg_of_neg (by linarith [hx.1]) hneg
      apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hcont
        (fun u hu => (hpos_pt u ⟨hu.1.le, hu.2⟩).le)
      exact ⟨0, ⟨le_refl 0, by norm_num⟩, hpos_pt 0 ⟨le_refl 0, by norm_num⟩⟩
    intro h0
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  · by_cases ht32 : t ≤ 3 / 2
    · have him : 0 < (segmentZeta (heightPoint x t)).im := by
        rw [segmentZeta_im_eq_paired_vertical x t hx01]
        have hneg := low_height_sum_negative_of_bound low_regular_bound hx01 ht_pos ht32
        linarith
      intro h0
      rw [h0, Complex.zero_im] at him
      exact lt_irrefl 0 him
    · push_neg at ht32
      by_cases ht7 : t ≤ 7
      · have hre : (segmentZeta (heightPoint x t)).re < 0 := by
          rw [segmentZeta_re_eq_horizontal x t hx]
          have h1x : 1 - x < x := by linarith [hx.1]
          have hcont : ContinuousOn (fun u : ℝ => (riemannZeta (heightPoint u t)).re) (Icc (1 - x) x) := by
            intro u hu
            have hu_ne : (heightPoint u t) ≠ 1 := by
              intro h
              have him : (heightPoint u t).im = (1 : ℂ).im := congrArg Complex.im h
              simp at him
              linarith [ht_pos]
            have hc : Continuous (fun v : ℝ => heightPoint v t) := by unfold heightPoint; fun_prop
            have hcomp : ContinuousAt (fun v : ℝ => (riemannZeta (heightPoint v t)).re) u :=
              Complex.continuous_re.continuousAt.comp
                (ContinuousAt.comp (f := fun v : ℝ => heightPoint v t)
                  (differentiableAt_riemannZeta hu_ne).continuousAt hc.continuousAt)
            exact hcomp.continuousWithinAt
          have hint_pos : 0 < ∫ u in (1 - x)..x, (riemannZeta (heightPoint u t)).re := by
            apply intervalIntegral.integral_pos h1x hcont
            · intro u hu
              have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2, hu.1], by linarith [hx.2, hu.2]⟩
              exact (middle_zeta_re_pos u hu01 t ⟨ht32.le, ht7⟩).le
            · exact ⟨x, ⟨h1x.le, le_refl x⟩, middle_zeta_re_pos x hx01 t ⟨ht32.le, ht7⟩⟩
          linarith
        intro h0
        rw [h0, Complex.zero_re] at hre
        exact lt_irrefl 0 hre
      · push_neg at ht7
        have him : (segmentZeta (heightPoint x t)).im < 0 := by
          rw [segmentZeta_im_eq_paired_vertical x t hx01]
          have htransfer : ∀ j ∈ Ioo (0 : ℝ) 1, highVertical j t = highVertical 2 t -
              (∫ v in j..2, (riemannZeta ((v : ℂ) + (t : ℂ) * Complex.I)).im) - Real.pi := by
            intro j hj
            simpa [highVertical, verticalZetaRe, heightPoint] using
              zeta_vertical_transfer j t hj.2 ht_pos
          have hem := high_em_compensated t ht7.le em_bound
          have hpos := large_height_positive_of_em x t hx01 ht7.le htransfer hem
          change 0 < verticalZetaRe x t + verticalZetaRe (1 - x) t at hpos
          linarith
        intro h0
        rw [h0, Complex.zero_im] at him
        exact lt_irrefl 0 him

end FinalGlue

end

end OMA.Mo94068

open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_94068.main := by
  intro s hs hzero
  have hmain : ∀ z : ℂ, z.re ∈ Set.Ioo (1 / 2 : ℝ) 1 →
      OMA.Mo94068.segmentZeta z = 0 → False := by
    intro z hz hzz
    by_cases hzim : 0 ≤ z.im
    · have hz_eq : z = OMA.Mo94068.heightPoint z.re z.im := by
        apply Complex.ext <;> simp [OMA.Mo94068.heightPoint]
      rw [hz_eq] at hzz
      exact OMA.Mo94068.segmentZeta_ne_zero_of_gt_half_nonneg hz hzim hzz
    · push_neg at hzim
      have hzc : conj z = OMA.Mo94068.heightPoint z.re (-z.im) := by
        apply Complex.ext <;> simp [OMA.Mo94068.heightPoint]
      have hzc0 : OMA.Mo94068.segmentZeta (conj z) = 0 := by
        rw [OMA.Mo94068.segmentZeta_conj, hzz, map_zero]
      rw [hzc] at hzc0
      exact OMA.Mo94068.segmentZeta_ne_zero_of_gt_half_nonneg hz (by linarith) hzc0
  have hseg : OMA.Mo94068.segmentZeta s = 0 := hzero
  by_contra hne
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · have h1s : OMA.Mo94068.segmentZeta (1 - s) = 0 := by
      rw [OMA.Mo94068.segmentZeta_reflection hs.1 hs.2, hseg, neg_zero]
    have hre1 : (1 - s).re ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
      simp [Complex.sub_re]
      exact ⟨by linarith, by linarith [hs.1]⟩
    exact hmain (1 - s) hre1 h1s
  · exact hne heq
  · exact hmain s ⟨hgt, hs.2⟩ hseg