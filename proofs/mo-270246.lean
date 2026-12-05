import OMAStatements.S_mo_270246
import Mathlib

open Set Filter Topology OMA.S_mo_270246

open scoped ContDiff

-- Counterexample: k = 0, U y = y 0.  The zero section forces t ↦ Φ t 0 to be constant on (-r, r).
-- A small bump u supported in (-r/2, r/2) gives h t = Φ t (jet u t) with h' = u * h ≥ 0 and
-- h (-3r/4) = h (3r/4), so h is constant on [-3r/4, 3r/4], contradicting h' 0 = u 0 * h 0 > 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270246.main) := by
  intro hmain
  obtain ⟨N, r, hr, Φ, hpos, hΦ⟩ := hmain 0 (fun y => y 0) (contDiff_apply ℝ ℝ 0)
  -- the zero section
  have hjz : ∀ x, jet (fun _ => (0:ℝ)) x = fun _ => 0 := fun x => by
    funext i
    simp [jet]
  have hA : ∀ x ∈ Ioo (-r) r, HasDerivAt (fun t => Φ t (fun _ => 0)) 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun t => Φ t (jet (fun _ => (0:ℝ)) t))
        (jet (fun _ => (0:ℝ)) x 0 * Φ x (jet (fun _ => (0:ℝ)) x)) x :=
      hΦ (fun _ => 0) contDiff_const x ⟨abs_lt.mpr hx, fun i _ => by simp [jet, hr]⟩
    simp only [hjz, zero_mul] at h1
    exact h1
  have hB : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r,
      Φ x (fun _ => 0) = Φ y (fun _ => 0) := by
    intro x hx y hy
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun t => Φ t (fun _ => 0)) isPreconnected_Ioo
      (fun t ht => (hA t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hA t ht).deriv) hx hy
  -- the bump
  obtain ⟨f, hfin, hfout⟩ : ∃ f : ContDiffBump (0:ℝ), f.rIn = r / 4 ∧ f.rOut = r / 2 :=
    ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, rfl, rfl⟩
  have hfs : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have hcont : Continuous (fun x => ∑ i ∈ Finset.range N, |iteratedDeriv i f x|) := by
    refine continuous_finset_sum _ (fun i _ => ?_)
    exact (hfs.continuous_iteratedDeriv i (by exact_mod_cast le_top)).abs
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn hcont.continuousOn
  have hC' : ∀ x ∈ Icc (-r) r, ∀ i < N, |iteratedDeriv i f x| ≤ C := by
    intro x hx i hi
    have h1 := hC x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at h1
    exact le_trans (Finset.single_le_sum (f := fun i => |iteratedDeriv i f x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)) h1
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨by linarith, by linarith⟩)
  obtain ⟨δ, hδpos, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * C < r := by
    refine ⟨r / (C + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun x => δ * f x := ⟨_, rfl⟩
  have husm : ContDiff ℝ ∞ u := by
    rw [hu]; exact contDiff_const.mul hfs
  have hujet : ∀ i x, iteratedDeriv i u x = δ * iteratedDeriv i f x := by
    intro i x
    rw [hu]; exact iteratedDeriv_const_mul_field δ _
  have hin : ∀ x ∈ Ioo (-r) r, inside N r x (jet u x) := by
    intro x hx
    refine ⟨abs_lt.mpr hx, fun i hi => ?_⟩
    show |iteratedDeriv i u x| < r
    rw [hujet, abs_mul, abs_of_pos hδpos]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hC' x ⟨hx.1.le, hx.2.le⟩ i hi) hδpos.le) hδC
  -- the function h
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun t => Φ t (jet u t) := ⟨_, rfl⟩
  have hder : ∀ x ∈ Ioo (-r) r, HasDerivAt h (u x * h x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t => Φ t (jet u t)) (jet u x 0 * Φ x (jet u x)) x :=
      hΦ u husm x (hin x hx)
    have h2 : jet u x 0 = u x := by
      show iteratedDeriv 0 u x = u x
      rw [iteratedDeriv_zero]
    rw [h2] at h1
    rw [hh]
    exact h1
  have hhpos : ∀ x ∈ Ioo (-r) r, 0 < h x := fun x hx => by
    rw [hh]; exact hpos x _ (hin x hx)
  have hunn : ∀ x, 0 ≤ u x := fun x => by
    rw [hu]; exact mul_nonneg hδpos.le f.nonneg
  have hmono : MonotoneOn h (Ioo (-r) r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hder x hx).deriv]
      exact mul_nonneg (hunn x) (hhpos x hx).le
  -- the jet of u vanishes away from the support
  have hzero : ∀ x, r / 2 < |x| → jet u x = fun _ => 0 := by
    intro x hx
    have hev : u =ᶠ[𝓝 x] fun _ => 0 := by
      have hopen : IsOpen {y : ℝ | r / 2 < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy' : f.rOut ≤ dist y 0 := by
        rw [Real.dist_eq, sub_zero, hfout]; exact le_of_lt hy
      rw [hu]
      show δ * f y = 0
      rw [f.zero_of_le_dist hy', mul_zero]
    funext i
    show iteratedDeriv i u x = 0
    rw [hev.iteratedDeriv_eq i]
    simp
  have ha1 : 3 * r / 4 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have ha2 : -(3 * r / 4) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hha : h (3 * r / 4) = Φ (3 * r / 4) (fun _ => 0) := by
    rw [hh]
    show Φ (3 * r / 4) (jet u (3 * r / 4)) = _
    rw [hzero (3 * r / 4) (by rw [abs_of_pos (by positivity)]; linarith)]
  have hha' : h (-(3 * r / 4)) = Φ (-(3 * r / 4)) (fun _ => 0) := by
    rw [hh]
    show Φ (-(3 * r / 4)) (jet u (-(3 * r / 4))) = _
    rw [hzero (-(3 * r / 4)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)]
  have heq : h (-(3 * r / 4)) = h (3 * r / 4) := by
    rw [hha, hha']; exact hB _ ha2 _ ha1
  have hconst : ∀ t ∈ Icc (-(3 * r / 4)) (3 * r / 4), h t = h (3 * r / 4) := by
    intro t ht
    have ht' : t ∈ Ioo (-r) r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hmono ha2 ht' ht.1
    have h2 := hmono ht' ha1 ht.2
    linarith
  have hev : h =ᶠ[𝓝 0] fun _ => h (3 * r / 4) := by
    filter_upwards [Icc_mem_nhds (show -(3 * r / 4) < 0 by linarith)
      (show (0:ℝ) < 3 * r / 4 by linarith)] with t ht
    exact hconst t ht
  have hd0 : HasDerivAt h 0 0 :=
    (hasDerivAt_const (0:ℝ) (h (3 * r / 4))).congr_of_eventuallyEq hev
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hfin0 := (hder 0 h0).unique hd0
  have hu0 : u 0 = δ := by
    rw [hu]
    show δ * f 0 = δ
    rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le), mul_one]
  rw [hu0] at hfin0
  have hpos0 := mul_pos hδpos (hhpos 0 h0)
  linarith
