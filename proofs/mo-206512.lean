import OMAStatements.S_mo_206512
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

-- Crux: ∀ (a b : ℝ), a < b → ∀ (f : ℝ → ℝ), ContDiff ℝ 1 f →
--   (∫ x in a..b, f x) = 0 →
--   (∫ x in a..b, (f x)^2) ≤ ((b - a)^2 / 6) * ∫ x in a..b, (deriv f x)^2.

open Set MeasureTheory
open scoped Interval

namespace OMA

open S_mo_206512

private theorem integral_sq_add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    (∫ x in a..b, (f x + c * g x) ^ 2) =
      (∫ x in a..b, f x ^ 2) + (2 * c) * (∫ x in a..b, f x * g x) +
        c ^ 2 * (∫ x in a..b, g x ^ 2) := by
  have hfun : (fun x => (f x + c * g x) ^ 2) =
      fun x => (f x ^ 2 + (2 * c) * (f x * g x)) + c ^ 2 * g x ^ 2 := by
    funext x
    ring
  rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · exact (hf.pow 2).intervalIntegrable _ _
  · exact (continuous_const.mul (hf.mul hg)).intervalIntegrable _ _
  · exact ((hf.pow 2).add (continuous_const.mul (hf.mul hg))).intervalIntegrable _ _
  · exact (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _

private theorem integral_sq_bound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * (∫ x in a..b, f x ^ 2) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let c : ℝ := -(∫ x in a..b, f x) / (b - a)
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun x => sq_nonneg (f x + c * (1 : ℝ)))
  rw [integral_sq_add hf (continuous_const (y := (1 : ℝ))) c] at h
  simp only [mul_one, one_pow, intervalIntegral.integral_const, smul_eq_mul] at h
  have hb : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have heq :
      (b - a) * ((∫ x in a..b, f x ^ 2) + (2 * c) * (∫ x in a..b, f x) +
        c ^ 2 * (b - a)) =
      (b - a) * (∫ x in a..b, f x ^ 2) - (∫ x in a..b, f x) ^ 2 := by
    dsimp [c]
    field_simp [hb]
    ring
  exact le_of_sub_nonneg (heq ▸ mul_nonneg (sub_pos.mpr hab).le h)

private theorem poincare_sq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hmean : (∫ x in a..b, f x) = 0) :
    (∫ x in a..b, f x ^ 2) ≤ ((b - a) ^ 2 / 6) * ∫ x in a..b, deriv f x ^ 2 := by
  let g : ℝ → ℝ := fun x => ∫ t in a..x, f t
  let E : ℝ := ∫ t in a..b, f t ^ 2
  let C : ℝ := (b - a) ^ 2 / 6
  have hC : 0 < C := div_pos (pow_pos (sub_pos.mpr hab) _) (by norm_num)
  have hfd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hg (x : ℝ) : HasDerivAt g (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a x)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter (hf.continuous.continuousAt)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hga : g a = 0 := by simp [g]
  have hgb : g b = 0 := hmean
  have hpoint (x : ℝ) (hx : x ∈ Icc a b) :
      g x ^ 2 ≤ ((x - a) * (b - x) / (b - a)) * E := by
    have hi₁ : g x ^ 2 ≤ (x - a) * (∫ t in a..x, f t ^ 2) :=
      integral_sq_bound hx.1 hf.continuous
    have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hf.continuous.pow 2).intervalIntegrable a x)
      ((hf.continuous.pow 2).intervalIntegrable x b)
    change (∫ t in a..x, f t ^ 2) + (∫ t in x..b, f t ^ 2) = E at hsum
    have hsub : (∫ t in x..b, f t) = -g x := by
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf.continuous.intervalIntegrable a x) (hf.continuous.intervalIntegrable x b)
      rw [hmean] at h
      dsimp [g]
      linarith
    have hi₂ := integral_sq_bound hx.2 hf.continuous
    rw [hsub, neg_sq] at hi₂
    have hleft := mul_le_mul_of_nonneg_left hi₁ (sub_nonneg.mpr hx.2)
    have hright := mul_le_mul_of_nonneg_left hi₂ (sub_nonneg.mpr hx.1)
    have hcomb : (b - a) * g x ^ 2 ≤ (x - a) * (b - x) * E := calc
      _ = (b - x) * g x ^ 2 + (x - a) * g x ^ 2 := by ring
      _ ≤ _ := add_le_add hleft hright
      _ = _ := by rw [← hsum]; ring
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hab)]
    simpa only [mul_comm (g x ^ 2)] using hcomb
  have hcont : Continuous (fun x => (x - a) * (b - x) / (b - a)) :=
    ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).div_const _
  have hweight : (∫ x in a..b, (x - a) * (b - x) / (b - a)) = C := by
    have heq : (fun x => (x - a) * (b - x) / (b - a)) =
        fun x => ((a + b) * x - x ^ 2 - a * b) / (b - a) := by
      funext x
      congr 1
      ring
    rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_sub,
      intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      integral_id, integral_pow, intervalIntegral.integral_const]
    · simp only [smul_eq_mul, Nat.cast_ofNat]
      dsimp [C]
      field_simp [sub_ne_zero.mpr hab.ne']
      ring
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact (continuous_id.pow 2).intervalIntegrable _ _
    · exact ((continuous_const.mul continuous_id).sub (continuous_id.pow 2)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  have hG := intervalIntegral.integral_mono_on (μ := volume) hab.le
    ((hgc.pow 2).intervalIntegrable a b) ((hcont.mul continuous_const).intervalIntegrable a b)
    hpoint
  change (∫ x in a..b, g x ^ 2) ≤ (∫ x in a..b, (x - a) * (b - x) / (b - a) * E) at hG
  rw [intervalIntegral.integral_mul_const, hweight] at hG
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hg x)
    (fun x _ => (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (hf.continuous.intervalIntegrable a b) (hfd.intervalIntegrable a b)
  have hcross : (∫ x in a..b, g x * deriv f x) = -E := by
    simpa [E, hga, hgb, pow_two] using hparts
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun x => sq_nonneg (g x + C * deriv f x))
  rw [integral_sq_add hgc hfd C, hcross] at h
  change E ≤ C * _
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_left _ hC
  calc
    0 ≤ (∫ x in a..b, g x ^ 2) + 2 * C * -E + C ^ 2 * ∫ x in a..b, deriv f x ^ 2 := h
    _ ≤ C * E + 2 * C * -E + C ^ 2 * ∫ x in a..b, deriv f x ^ 2 := by linarith
    _ = (C * (∫ x in a..b, deriv f x ^ 2) - E) * C := by ring

private theorem descent_le {m : ℕ} {c : ℝ} (hc : 0 ≤ c) {F : ℕ → ℝ}
    (h : ∀ j < m, F j ≤ c * F (j + 1)) {j : ℕ} (hj : j ≤ m) :
    F j ≤ c ^ (m - j) * F m := by
  apply Nat.decreasingInduction' (P := fun k => F k ≤ c ^ (m - k) * F m) _ hj
  · simp
  · intro k hk _ ih
    calc
      F k ≤ c * F (k + 1) := h k hk
      _ ≤ c * (c ^ (m - (k + 1)) * F m) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (m - k) * F m := by
        rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
        ring

private theorem contDiff_one_iterated {m k : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (m : ℕ) u) (hk : k < m) :
    ContDiff ℝ 1 (iteratedDeriv k u) :=
  (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
    (hu.of_le (by exact_mod_cast Nat.succ_le_of_lt hk))).2

private theorem sobolev_sq_estimate (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) (hm : HasZeroMoments m a b u) (j : ℕ) (hj : j ≤ m) :
    sobolevL2SeminormSq j a b u ≤
      ((b - a) ^ 2 / 6) ^ (m - j) * sobolevL2SeminormSq m a b u := by
  apply descent_le (by positivity : 0 ≤ (b - a) ^ 2 / 6) _ hj
  intro k hk
  simpa only [sobolevL2SeminormSq, iteratedDeriv_succ] using
    poincare_sq hab (contDiff_one_iterated hu hk) (hm k hk)

private theorem mean_abs_bound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) (hm : (∫ y in a..b, f y) = 0) (x : ℝ) :
    (b - a) * |f x| ≤ ∫ y in a..b, |f x - f y| := by
  have heq : (∫ y in a..b, f x - f y) = (b - a) * f x := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
      (hf.intervalIntegrable a b), hm, intervalIntegral.integral_const]
    simp
  calc
    (b - a) * |f x| = |∫ y in a..b, f x - f y| := by
      rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
    _ ≤ _ := intervalIntegral.abs_integral_le_integral_abs hab

private theorem abs_sub_le_integral {s t : ℝ} (hst : s ≤ t) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) :
    |f t - f s| ≤ ∫ z in s..t, |deriv f z| := by
  rw [← intervalIntegral.integral_deriv_eq_sub
    (fun z _ => (hf.differentiable (by norm_num)).differentiableAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable s t)]
  exact intervalIntegral.abs_integral_le_integral_abs hst

private theorem poincare_abs {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hm : (∫ y in a..b, f y) = 0) :
    (∫ y in a..b, |f y|) ≤ (b - a) * ∫ y in a..b, |deriv f y| := by
  let D : ℝ := ∫ y in a..b, |deriv f y|
  have hd : Continuous (fun z => |deriv f z|) := (hf.continuous_deriv le_rfl).abs
  have hmono {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      (∫ z in s..t, |deriv f z|) ≤ D :=
    intervalIntegral.integral_mono_interval hs hst ht
      (Filter.Eventually.of_forall fun z => abs_nonneg (deriv f z)) (hd.intervalIntegrable a b)
  have hpoint (x : ℝ) (hx : x ∈ Icc a b) : |f x| ≤ D := by
    have hxy (y : ℝ) (hy : y ∈ Icc a b) : |f x - f y| ≤ D := by
      rcases le_total y x with hyx | hxy
      · exact (abs_sub_le_integral hyx hf).trans (hmono hy.1 hyx hx.2)
      · rw [abs_sub_comm]
        exact (abs_sub_le_integral hxy hf).trans (hmono hx.1 hxy hy.2)
    have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
      ((continuous_const.sub hf.continuous).abs.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) hxy
    change (∫ y in a..b, |f x - f y|) ≤ (∫ _ in a..b, D) at hi
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    exact le_of_mul_le_mul_left ((mean_abs_bound hab.le hf.continuous hm x).trans hi)
      (sub_pos.mpr hab)
  calc
    (∫ y in a..b, |f y|) ≤ ∫ _ in a..b, D :=
      intervalIntegral.integral_mono_on hab.le (hf.continuous.abs.intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b) hpoint
    _ = (b - a) * D := by rw [intervalIntegral.integral_const, smul_eq_mul]

private theorem sobolev_abs_estimate (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) (hm : HasZeroMoments m a b u) (j : ℕ) (hj : j ≤ m) :
    sobolevL1Seminorm j a b u ≤ (b - a) ^ (m - j) * sobolevL1Seminorm m a b u := by
  apply descent_le (sub_nonneg.mpr hab.le) _ hj
  intro k hk
  simpa only [sobolevL1Seminorm, iteratedDeriv_succ] using
    poincare_abs hab (contDiff_one_iterated hu hk) (hm k hk)

private theorem integral_abs_distance {a b x : ℝ} (hx : x ∈ Icc a b) :
    (∫ y in a..b, |x - y|) ≤ (b - a) ^ 2 / 2 := by
  have hc : Continuous (fun y => |x - y|) := (continuous_const.sub continuous_id).abs
  have hleft : (∫ y in a..x, |x - y|) = (x - a) ^ 2 / 2 := by
    calc
      _ = ∫ y in a..x, x - y := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hx.1]
        intro y hy
        exact abs_of_nonneg (sub_nonneg.mpr hy.2)
      _ = _ := by
        rw [intervalIntegral.integral_sub (g := fun y : ℝ => y) (continuous_const.intervalIntegrable a x)
          (continuous_id.intervalIntegrable a x), intervalIntegral.integral_const, integral_id,
          smul_eq_mul]
        ring
  have hright : (∫ y in x..b, |x - y|) = (b - x) ^ 2 / 2 := by
    calc
      _ = ∫ y in x..b, y - x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hx.2]
        intro y hy
        change |x - y| = y - x
        rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      _ = _ := by
        rw [intervalIntegral.integral_sub (f := fun y : ℝ => y) (continuous_id.intervalIntegrable x b)
          (continuous_const.intervalIntegrable x b), intervalIntegral.integral_const, integral_id,
          smul_eq_mul]
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a x) (hc.intervalIntegrable x b), hleft, hright]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]

private theorem poincare_sup {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hm : (∫ y in a..b, f y) = 0)
    (hd : ∀ y ∈ Icc a b, |deriv f y| ≤ M) (x : ℝ) (hx : x ∈ Icc a b) :
    |f x| ≤ ((b - a) / 2) * M := by
  have hmono {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      |f t - f s| ≤ M * (t - s) := by
    calc
      _ ≤ ∫ z in s..t, |deriv f z| := abs_sub_le_integral hst hf
      _ ≤ ∫ _ in s..t, M := intervalIntegral.integral_mono_on hst
        ((hf.continuous_deriv le_rfl).abs.intervalIntegrable s t)
        (continuous_const.intervalIntegrable s t)
        (fun z hz => hd z ⟨hs.trans hz.1, hz.2.trans ht⟩)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hxy (y : ℝ) (hy : y ∈ Icc a b) : |f x - f y| ≤ M * |x - y| := by
    rcases le_total y x with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hmono hy.1 hyx hx.2
    · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hmono hx.1 hxy hy.2
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    ((continuous_const.sub hf.continuous).abs.intervalIntegrable a b)
    ((continuous_const.mul (continuous_const.sub continuous_id).abs).intervalIntegrable a b)
    hxy
  change (∫ y in a..b, |f x - f y|) ≤ (∫ y in a..b, M * |x - y|) at hi
  rw [intervalIntegral.integral_const_mul] at hi
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  calc
    (b - a) * |f x| ≤ ∫ y in a..b, |f x - f y| := mean_abs_bound hab.le hf.continuous hm x
    _ ≤ M * (∫ y in a..b, |x - y|) := hi
    _ ≤ M * ((b - a) ^ 2 / 2) := mul_le_mul_of_nonneg_left (integral_abs_distance hx) hM
    _ = (b - a) * (((b - a) / 2) * M) := by ring

private theorem sobolev_sup_estimate (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (M : ℝ) (hu : ContDiff ℝ (m : ℕ) u) (hm : HasZeroMoments m a b u) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Icc a b, |iteratedDeriv m u x| ≤ M) (j : ℕ) (hj : j ≤ m) :
    ∀ x ∈ Icc a b, |iteratedDeriv j u x| ≤ ((b - a) / 2) ^ (m - j) * M := by
  let c : ℝ := (b - a) / 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  apply Nat.decreasingInduction'
    (P := fun k => ∀ x ∈ Icc a b, |iteratedDeriv k u x| ≤ c ^ (m - k) * M) _ hj
  · simpa using hb
  · intro k hk _ ih x hx
    have hi : ∀ y ∈ Icc a b, |deriv (iteratedDeriv k u) y| ≤ c ^ (m - (k + 1)) * M := by
      simpa only [iteratedDeriv_succ] using ih
    calc
      _ ≤ c * (c ^ (m - (k + 1)) * M) :=
        poincare_sup hab (mul_nonneg (pow_nonneg hc _) hM)
          (contDiff_one_iterated hu hk) (hm k hk) hi x hx
      _ = _ := by
        rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
        ring

private theorem sup_sharp (a b : ℝ) (hab : a < b) :
    let v : ℝ → ℝ := fun x => x - (a + b) / 2
    ContDiff ℝ (1 : ℕ) v ∧ HasZeroMoments 1 a b v ∧
      (∀ x ∈ Icc a b, |iteratedDeriv 1 v x| ≤ 1) ∧
      |iteratedDeriv 0 v b| = (b - a) / 2 := by
  let v : ℝ → ℝ := fun x => x - (a + b) / 2
  change ContDiff ℝ (1 : ℕ) v ∧ HasZeroMoments 1 a b v ∧
    (∀ x ∈ Icc a b, |iteratedDeriv 1 v x| ≤ 1) ∧ |iteratedDeriv 0 v b| = _
  refine ⟨contDiff_id.sub contDiff_const, ?_, ?_, ?_⟩
  · intro k hk
    have : k = 0 := by omega
    subst k
    simp only [iteratedDeriv_zero, v]
    rw [intervalIntegral.integral_sub (f := fun y : ℝ => y) (continuous_id.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b), integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  · intro x _
    have hd : HasDerivAt v 1 x := (hasDerivAt_id x).sub_const ((a + b) / 2)
    simp [iteratedDeriv_succ, hd.deriv]
  · simp only [iteratedDeriv_zero, v]
    rw [abs_of_nonneg (by linarith : 0 ≤ b - (a + b) / 2)]
    ring

private theorem segment_taylor (d m : ℕ) (hm : 1 ≤ m) (R M : ℝ) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (G : Set (Fin d → ℝ))
    (hdiam : ∀ x ∈ G, ∀ y ∈ G, euclidDistSq x y ≤ R ^ 2)
    (u : (Fin d → ℝ) → ℝ)
    (hu : ∀ x ∈ G, ∀ y ∈ G,
      ContDiffOn ℝ (m : ℕ) (fun t => u (S_mo_206512.lineSegment y x t)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |iteratedDeriv m (fun s => u (S_mo_206512.lineSegment y x s)) t| ≤
          M * (Real.sqrt (euclidDistSq x y)) ^ m)
    (x : Fin d → ℝ) (hx : x ∈ G) (y : Fin d → ℝ) (hy : y ∈ G) :
    |u x - taylorWithinEval (fun t => u (S_mo_206512.lineSegment y x t))
      (m - 1) (Icc 0 1) 0 1| ≤ M * R ^ m / (m.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  let f : ℝ → ℝ := fun t => u (S_mo_206512.lineSegment y x t)
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hcont : ContDiffOn ℝ (↑n + 1) f [[0, 1]] := by
    rw [uIcc_of_le h01]
    exact_mod_cast (hu x hx y hy).1
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := n) (show (0 : ℝ) ≠ 1 by norm_num) hcont
  rw [uIoo_of_le h01] at ht
  rw [uIcc_of_le h01, sub_zero, one_pow, mul_one] at he
  have hfx : f 1 = u x := by
    change u (S_mo_206512.lineSegment y x 1) = u x
    apply congrArg u
    funext i
    simp only [S_mo_206512.lineSegment, one_mul]
    ring
  have hrad : Real.sqrt (euclidDistSq x y) ≤ R := by
    simpa only [Real.sqrt_sq hR] using Real.sqrt_le_sqrt (hdiam x hx y hy)
  have hp := (hu x hx y hy).2 t ⟨ht.1.le, ht.2.le⟩
  rw [← hfx]
  change |f 1 - taylorWithinEval f (n + 1 - 1) (Icc 0 1) 0 1| ≤ _
  rw [Nat.add_sub_cancel, he, abs_div, abs_of_nonneg (by positivity : 0 ≤ (↑(n + 1).factorial : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact hp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrad _) hM)

private theorem iteratedDeriv_sub_fun {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (k : ℕ) f) (hg : ContDiff ℝ (k : ℕ) g) :
    iteratedDeriv k (fun x => f x - g x) =
      fun x => iteratedDeriv k f x - iteratedDeriv k g x :=
  funext fun _ => iteratedDeriv_sub hf.contDiffAt hg.contDiffAt

private theorem moment_polynomial (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) :
    ∃ q : ℝ → ℝ, IsPolyDegLt m q ∧ ContDiff ℝ ⊤ q ∧
      (∀ k ≥ m, ∀ x, iteratedDeriv k q x = 0) ∧
      HasZeroMoments m a b (fun x => u x - q x) := by
  induction m generalizing u with
  | zero =>
    refine ⟨fun _ => 0, ⟨fun _ => 0, by simp⟩, contDiff_const, ?_, ?_⟩
    · intro k _ x
      simp
    · intro k hk
      omega
  | succ n ih =>
    let avg : ℝ := (∫ x in a..b, iteratedDeriv n u x) / (b - a)
    let A : ℝ := avg / n.factorial
    let p : ℝ → ℝ := fun x => A * x ^ n
    let w : ℝ → ℝ := fun x => u x - p x
    have habne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hn : (n : WithTop ℕ∞) ≤ (↑(n + 1) : WithTop ℕ∞) := by exact_mod_cast n.le_succ
    have hp : ContDiff ℝ ⊤ p := contDiff_const.mul (contDiff_id.pow n)
    have hw : ContDiff ℝ (n : ℕ) w := (hu.of_le hn).sub (hp.of_le (by simp))
    have hpd : iteratedDeriv n p = fun _ => avg := by
      funext x
      change iteratedDeriv n (fun x : ℝ => A * x ^ n) x = avg
      rw [iteratedDeriv_const_mul_field A (fun x : ℝ => x ^ n), iteratedDeriv_pow,
        Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      dsimp only [A]
      exact div_mul_cancel₀ _ (by positivity)
    have hwm : (∫ x in a..b, iteratedDeriv n w x) = 0 := by
      change (∫ x in a..b, iteratedDeriv n (fun y => u y - p y) x) = 0
      rw [iteratedDeriv_sub_fun (hu.of_le hn) (hp.of_le (by simp)), hpd]
      rw [intervalIntegral.integral_sub
        (((hu.of_le hn).continuous_iteratedDeriv n le_rfl).intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [avg]
      rw [mul_comm (b - a), div_mul_cancel₀ _ habne, sub_self]
    obtain ⟨q, ⟨c, hc⟩, hq, hqd, hqm⟩ := ih w hw
    refine ⟨p + q, ?_, hp.add hq, ?_, ?_⟩
    · refine ⟨Fin.lastCases A c, fun x => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [p, hc, add_comm]
    · intro k hk x
      rw [iteratedDeriv_add (hp.of_le (by simp)).contDiffAt (hq.of_le (by simp)).contDiffAt,
        hqd k (by omega) x]
      change iteratedDeriv k (fun x : ℝ => A * x ^ n) x + 0 = 0
      rw [iteratedDeriv_const_mul_field A (fun x : ℝ => x ^ n), iteratedDeriv_pow,
        Nat.descFactorial_eq_zero_iff_lt.mpr (show n < k by omega)]
      simp
    · have heq : (fun x => u x - (p + q) x) = (fun x => w x - q x) := by
        funext x
        change u x - (p x + q x) = u x - p x - q x
        ring
      rw [heq]
      intro k hk
      by_cases hkn : k < n
      · exact hqm k hkn
      · have : k = n := by omega
        subst k
        have hqzero : iteratedDeriv n q = fun _ => 0 := funext (hqd n le_rfl)
        rw [iteratedDeriv_sub_fun hw (hq.of_le (by simp)), hqzero]
        simpa using hwm

private theorem corrected_functional (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) :
    (∃ q : ℝ → ℝ, IsPolyDegLt m q ∧
      ContDiff ℝ (m : ℕ) (fun x => u x - q x) ∧
      HasZeroMoments m a b (fun x => u x - q x) ∧
      ∀ x : ℝ, iteratedDeriv m (fun y => u y - q y) x = iteratedDeriv m u x) ∧
    (∀ (F : (ℝ → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
      (∀ (v q : ℝ → ℝ), IsPolyDegLt m q → F (fun x => v x - q x) = F v) →
      (∀ v : ℝ → ℝ, ContDiff ℝ (m : ℕ) v →
        |F v| ≤ K * ∑ j ∈ Finset.range (m + 1), Real.sqrt (sobolevL2SeminormSq j a b v)) →
      |F u| ≤ K *
        (∑ j ∈ Finset.range (m + 1), Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j))) *
        Real.sqrt (sobolevL2SeminormSq m a b u)) := by
  obtain ⟨q, hq, hqs, hqd, hz⟩ := moment_polynomial a b hab m u hu
  let v : ℝ → ℝ := fun x => u x - q x
  have hv : ContDiff ℝ (m : ℕ) v := hu.sub (hqs.of_le (by simp))
  have hd : iteratedDeriv m v = iteratedDeriv m u := by
    change iteratedDeriv m (fun x => u x - q x) = _
    rw [iteratedDeriv_sub_fun hu (hqs.of_le (by simp))]
    simp only [hqd m le_rfl, sub_zero]
  refine ⟨⟨q, hq, hv, hz, congrFun hd⟩, ?_⟩
  intro F K hK hinv hbound
  have htop : sobolevL2SeminormSq m a b v = sobolevL2SeminormSq m a b u := by
    unfold sobolevL2SeminormSq
    rw [hd]
  let c : ℝ := (b - a) ^ 2 / 6
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum : (∑ j ∈ Finset.range (m + 1), Real.sqrt (sobolevL2SeminormSq j a b v)) ≤
      ∑ j ∈ Finset.range (m + 1), Real.sqrt (c ^ (m - j)) *
        Real.sqrt (sobolevL2SeminormSq m a b u) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjm : j ≤ m := by simpa using hj
    rw [← Real.sqrt_mul (pow_nonneg hc _), ← htop]
    exact Real.sqrt_le_sqrt (sobolev_sq_estimate a b hab m v hv hz j hjm)
  calc
    |F u| = |F v| := congrArg abs (hinv u q hq).symm
    _ ≤ _ := hbound v hv
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hK
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_206512.main := by
  exact ⟨⟨sobolev_sup_estimate, sup_sharp⟩, sobolev_sq_estimate, sobolev_abs_estimate,
    segment_taylor, corrected_functional⟩
