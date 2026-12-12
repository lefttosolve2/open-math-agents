import OMAStatements.S_mo_222966

/-!
# The boundary issue in the Schauder argument

Interior Schauder gives the extra derivative on compact subsets of an
overlap. The constant also depends on the separation from the boundary of
the domain on which the elliptic equation is used. In particular, a bound
on the metric coefficients in two coordinate balls does not by itself
control such a constant up to the edges of their overlap. This distinction
applies regardless of whether a given definition of harmonic radius uses
only coefficient bounds or also records transition estimates.

Here the Euclidean plane has complex coordinate w. In the second chart,
write w=f(z)=z−(1−z)sqrt(1−z)/8, with the principal branch on the disk.
Its derivative stays within 3/8 of 1, so the perturbation estimate on
line segments proves injectivity. The holomorphic inverse chart is
harmonic for the Euclidean metric, coordinate by coordinate by the
harmonicity of a holomorphic function's real and imaginary parts.
Both chart ranges are exactly unit disks. The pullback Euclidean metric
is |f′|² times the identity matrix because the real differential of f
is multiplication by the complex number f′. In those coordinates the
inverse metric is |f′|⁻² times the identity matrix. A secant estimate for
the principal square root supplies the stated half-Hölder bounds.

At z=1−r² for 0<r<1/2, the point z and its image f(z) both belong to
their respective unit disks. The second derivative has modulus
3/(32r), which is unbounded through this overlap. The complex derivative
of f′ is the real second directional derivative of f in the unit real
direction, so it also obstructs a full C² bound for the transition.
The exact separation bound makes visible where the interior argument
applies. The example concerns the whole-overlap estimate and is locally
analytic throughout the overlap.

For an example of the harmonic-coordinate estimates with smaller
balls and overlap control, see Anderson and Cheeger, C^α-compactness
for manifolds with Ricci curvature and injectivity radius bounded below,
J. Differential Geom. 35 (1992), 265–281, §1.
https://projecteuclid.org/journals/journal-of-differential-geometry/volume-35/issue-2/C%CE%B1-compactness-for-manifolds-with-Ricci-curvature-and-injectivity-radius/10.4310/jdg/1214448075.full
-/

open Set Filter Metric
open scoped Topology

namespace OMA.S_mo_222966

noncomputable section

theorem root_sq (z : ℂ) : root z ^ 2 = z := by
  rw [root, ← Complex.cpow_nat_mul]
  norm_num

theorem root_nonzero {z : ℂ} (hz : z ≠ 0) : root z ≠ 0 := by
  intro h
  exact hz (by simpa [h] using (root_sq z).symm)

theorem diskRe {z : ℂ} (hz : z ∈ disk) : 0 < (1 - z).re := by
  have h : ‖z‖ < 1 := by simpa [disk] using hz
  simp only [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm z]

theorem root_hasDeriv (z : ℂ) (hz : z ∈ disk) :
    HasDerivAt (fun w : ℂ => root (1 - w)) (-(root (1 - z))⁻¹ / 2) z := by
  have h := ((hasDerivAt_id z).const_sub (1 : ℂ)).cpow_const (c := (2⁻¹ : ℂ))
    (Or.inl (diskRe hz))
  have hpow : (2⁻¹ : ℂ) - 1 = -(2⁻¹ : ℂ) := by norm_num
  simpa [root, hpow, Complex.cpow_neg, div_eq_inv_mul, mul_comm] using h

theorem chart_hasDeriv (z : ℂ) (hz : z ∈ disk) :
    HasDerivAt chart (chartDeriv z) z := by
  have h := (hasDerivAt_id z).sub
    ((((hasDerivAt_id z).const_sub (1 : ℂ)).mul (root_hasDeriv z hz)).div_const 8)
  have hz' : 1 - z ≠ 0 := by
    intro hzero
    simpa [hzero] using diskRe hz
  have hr := root_nonzero hz'
  have heq : (1 - z) * ((root (1 - z))⁻¹) = root (1 - z) := by
    calc
      (1 - z) * (root (1 - z))⁻¹ = (root (1 - z))^2 * (root (1 - z))⁻¹ :=
        congrArg (fun x : ℂ => x * (root (1 - z))⁻¹) (root_sq (1 - z)).symm
      _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hr, mul_one]
  change HasDerivAt chart _ z at h
  apply h.congr_deriv
  simp only [chartDeriv, id_eq, one_mul, neg_mul]
  rw [show -(root (1 - z))⁻¹ / 2 = (root (1 - z))⁻¹ * (-(1/2 : ℂ)) by ring,
    ← mul_assoc, heq]
  ring

theorem chartDeriv_hasDeriv (z : ℂ) (hz : z ∈ disk) :
    HasDerivAt chartDeriv (-(3 / 32 : ℂ) * (root (1 - z))⁻¹) z := by
  have h := ((root_hasDeriv z hz).const_mul (3 / 16 : ℂ)).const_add 1
  change HasDerivAt chartDeriv _ z at h
  apply h.congr_deriv
  ring

theorem root_norm (z : ℂ) : ‖root z‖ = Real.sqrt ‖z‖ := by
  rw [root, Real.sqrt_eq_rpow]
  simpa using Complex.norm_cpow_inv_nat z 2

theorem root_angle_bound {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ (root z).re ∧ |(root z).im| ≤ (root z).re := by
  rw [root, Complex.cpow_inv_two_re, Complex.abs_cpow_inv_two_im]
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by linarith)⟩

theorem root_holder {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖root z - root w‖ ≤ Real.sqrt ‖z - w‖ := by
  have hz' := root_angle_bound hz
  have hw' := root_angle_bound hw
  let a := root z
  let b := root w
  have hd : 0 ≤ a.re * b.re + a.im * b.im := by
    have h : |a.im * b.im| ≤ a.re * b.re := by
      rw [abs_mul]
      exact mul_le_mul hz'.2 hw'.2 (abs_nonneg _) hz'.1
    linarith [neg_abs_le (a.im * b.im)]
  have hn : ‖a - b‖ ≤ ‖a + b‖ := by
    have hh : ‖a - b‖^2 ≤ ‖a + b‖^2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      linarith only [hd, show
          (a.re + b.re) * (a.re + b.re) + (a.im + b.im) * (a.im + b.im) -
          ((a.re - b.re) * (a.re - b.re) + (a.im - b.im) * (a.im - b.im)) =
          4 * (a.re * b.re + a.im * b.im) by ring]
    nlinarith only [hh, norm_nonneg (a - b), norm_nonneg (a + b)]
  have he : z - w = (a - b) * (a + b) := by
    calc
      z - w = a^2 - b^2 := congrArg₂ (· - ·) (root_sq z).symm (root_sq w).symm
      _ = _ := by ring
  apply (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).2
  rw [he, norm_mul, pow_two]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

theorem root_bounded {z : ℂ} (hz : z ∈ disk) : ‖root (1-z)‖ ≤ 2 := by
  have h : ‖z‖ < 1 := by simpa [disk] using hz
  have hh : ‖(1:ℂ)-z‖ ≤ 2 := by
    have hm := norm_sub_le (1 : ℂ) z
    simp only [norm_one] at hm
    linarith
  rw [root_norm]
  apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).2
  linarith

theorem chartDeriv_perturb (z : ℂ) (hz : z ∈ disk) : ‖chartDeriv z - 1‖ ≤ 3/8 := by
  have h := root_bounded hz
  rw [chartDeriv, add_sub_cancel_left, norm_mul]
  have hnum : ‖(3 / 16 : ℂ)‖ = (3/16 : ℝ) := by norm_num [norm_div]
  rw [hnum]
  linarith

theorem chartDeriv_bounds (z : ℂ) (hz : z ∈ disk) : 5/8 ≤ ‖chartDeriv z‖ ∧ ‖chartDeriv z‖ ≤ 11/8 := by
  have h := chartDeriv_perturb z hz
  have ha : ‖chartDeriv z‖ ≤ ‖chartDeriv z - 1‖ + 1 := by
    simpa using norm_add_le (chartDeriv z - 1) (1 : ℂ)
  have hb : 1 ≤ ‖chartDeriv z - 1‖ + ‖chartDeriv z‖ := by
    simpa [add_comm] using norm_sub_le (chartDeriv z) (chartDeriv z - 1)
  constructor <;> linarith

theorem metric_bounds (z : ℂ) (hz : z ∈ disk) : 1/4 ≤ factor z ∧ factor z ≤ 2 := by
  have hh := chartDeriv_bounds z hz
  unfold factor
  constructor <;> nlinarith [norm_nonneg (chartDeriv z)]

theorem chartDeriv_holder (z w : ℂ) (hz : z ∈ disk) (hw : w ∈ disk) :
    ‖chartDeriv z - chartDeriv w‖ ≤ (3/16) * Real.sqrt ‖z-w‖ := by
  have hh := root_holder (diskRe hz).le (diskRe hw).le
  rw [show 1 - z - (1 - w) = -(z-w) by ring, norm_neg] at hh
  rw [chartDeriv, chartDeriv, show
    1 + (3 / 16 : ℂ) * root (1 - z) - (1 + 3 / 16 * root (1 - w)) =
      (3 / 16) * (root (1 - z) - root (1 - w)) by ring, norm_mul]
  have hnum : ‖(3 / 16 : ℂ)‖ = (3/16 : ℝ) := by norm_num [norm_div]
  exact hnum ▸ mul_le_mul_of_nonneg_left hh (by norm_num)

theorem metric_holder (z w : ℂ) (hz : z ∈ disk) (hw : w ∈ disk) :
    |factor z - factor w| ≤ Real.sqrt ‖z-w‖ := by
  have hd := chartDeriv_holder z w hz hw
  have he : |‖chartDeriv z‖ - ‖chartDeriv w‖| ≤ (3/16) * Real.sqrt ‖z-w‖ :=
    (abs_norm_sub_norm_le _ _).trans hd
  have hs : 0 ≤ ‖chartDeriv z‖ + ‖chartDeriv w‖ := by positivity
  have ht : ‖chartDeriv z‖ + ‖chartDeriv w‖ ≤ 3 := by
    linarith [(chartDeriv_bounds z hz).2, (chartDeriv_bounds w hw).2]
  rw [factor, factor, sq_sub_sq, abs_mul, abs_of_nonneg hs]
  have hp := mul_le_mul he ht hs (by positivity : 0 ≤ (3/16) * Real.sqrt ‖z-w‖)
  nlinarith [Real.sqrt_nonneg ‖z-w‖]


theorem inverse_metric_holder (z w : ℂ) (hz : z ∈ disk) (hw : w ∈ disk) :
    |(factor z)⁻¹ - (factor w)⁻¹| ≤ 16 * Real.sqrt ‖z-w‖ := by
  have h₁ : (1/4 : ℝ) ≤ factor z := (metric_bounds z hz).1
  have h₂ : (1/4 : ℝ) ≤ factor w := (metric_bounds w hw).1
  have hp : 0 < factor z * factor w := mul_pos (by linarith) (by linarith)
  have he : (factor z)⁻¹ - (factor w)⁻¹ = (factor w - factor z) / (factor z * factor w) := by
    field_simp
  rw [he, abs_div, abs_of_pos hp, abs_sub_comm]
  apply (div_le_iff₀ hp).2
  apply (metric_holder z w hz hw).trans
  have hh : (1/4 : ℝ)*(1/4) ≤ factor z * factor w :=
    mul_le_mul h₁ h₂ (by norm_num) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 16 * Real.sqrt ‖z-w‖ by positivity)]

theorem chart_inj : InjOn chart disk := by
  intro z hz w hw he
  let g : ℂ → ℂ := fun s => chart s - s
  have hg (s : ℂ) (hs : s ∈ disk) : HasDerivAt g (chartDeriv s - 1) s :=
    (chart_hasDeriv s hs).sub (hasDerivAt_id s)
  have hl := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hg s hs).differentiableAt)
    (fun s hs => (hg s hs).deriv ▸ chartDeriv_perturb s hs)
    (convex_ball (0 : ℂ) 1) hz hw
  have hh : g w - g z = -(w-z) := by dsimp [g]; rw [he]; ring
  rw [hh, norm_neg] at hl
  have hz' : ‖w-z‖ = 0 := by linarith [norm_nonneg (w-z)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz')).symm

theorem chart_analytic : AnalyticOnNhd ℂ chart disk :=
  DifferentiableOn.analyticOnNhd
    (fun z hz => (chart_hasDeriv z hz).differentiableAt.differentiableWithinAt) isOpen_ball

theorem image_open : IsOpen (chart '' disk) := by
  have hd : IsPreconnected disk := (convex_ball (0 : ℂ) 1).isPreconnected
  have h := chart_analytic.is_constant_or_isOpen hd
  rcases h with ⟨c, hc⟩ | h
  · have ha : (0 : ℂ) ∈ disk := by norm_num [disk]
    have hb : (1 / 2 : ℂ) ∈ disk := by norm_num [disk, norm_div]
    have he := chart_inj ha hb ((hc 0 ha).trans (hc _ hb).symm)
    norm_num at he
  · exact h disk (subset_refl _) isOpen_ball

theorem chart_second (z : ℂ) (hz : z ∈ disk) :
    deriv (deriv chart) z = -(3 / 32 : ℂ) * (root (1-z))⁻¹ := by
  have hopen : IsOpen disk := isOpen_ball
  have he : deriv chart =ᶠ[𝓝 z] chartDeriv := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (chart_hasDeriv w hw).deriv
  exact he.deriv_eq.trans (chartDeriv_hasDeriv z hz).deriv

theorem sqrt_of_sq {r : ℝ} (hr : 0 ≤ r) : root (↑(r^2) : ℂ) = (r : ℂ) := by
  have h := root_sq (↑(r^2) : ℂ)
  have he : (root (↑(r^2) : ℂ) - (r : ℂ)) * (root (↑(r^2) : ℂ) + (r : ℂ)) = 0 := by
    push_cast at h ⊢
    linear_combination h
  rcases mul_eq_zero.mp he with h₁ | h₂
  · exact sub_eq_zero.mp h₁
  · have hh : 0 ≤ (root (↑(r^2) : ℂ)).re := (root_angle_bound (z := (↑(r^2) : ℂ)) (by rw [Complex.ofReal_re]; positivity)).1
    have hre := congrArg Complex.re h₂
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hr' : r = 0 := by linarith
    subst r
    simpa using sub_eq_zero.mp (by simpa using h₂ : root (0 : ℂ) - 0 = 0)

theorem overlap_witness (r : ℝ) (hr : 0 < r) (hhi : r < 1/2) :
    let z : ℂ := ↑(1 - r^2 : ℝ)
    z ∈ disk ∧ chart z ∈ disk ∧ ‖deriv (deriv chart) z‖ = 3 / (32*r) := by
  intro z
  have hcoef : 1 - z = (↑(r^2) : ℂ) := by dsimp [z]; push_cast; ring
  have hroot : root (1-z) = (r : ℂ) := hcoef ▸ sqrt_of_sq hr.le
  have hz0 : 0 < 1 - r^2 := by nlinarith
  have hz : z ∈ disk := by
    rw [disk, mem_ball_zero_iff]
    change ‖(↑(1 - r^2 : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
    nlinarith
  have hchart : chart z = (↑(1 - r^2 - r^3 / 8 : ℝ) : ℂ) := by
    rw [chart, hcoef]
    rw [← hcoef, hroot, hcoef]
    dsimp [z]
    push_cast
    ring
  have hc0 : 0 < 1 - r^2 - r^3/8 := by
    nlinarith [show r^3 < 1/8 from
      (pow_lt_pow_left₀ hhi hr.le (by norm_num : (3:ℕ) ≠ 0)).trans_eq (by norm_num)]
  refine ⟨hz, ?_, ?_⟩
  · rw [hchart]
    simp only [disk, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    nlinarith [pow_pos hr 3]
  · rw [chart_second z hz, hroot, norm_mul, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    have hh : ‖(3 / 32 : ℂ)‖ = (3 / 32 : ℝ) := by norm_num [norm_div]
    rw [hh]
    field_simp

theorem second_unbounded (B : ℝ) :
    ∃ z ∈ disk, chart z ∈ disk ∧ B < ‖deriv (deriv chart) z‖ := by
  let r : ℝ := (64 * (|B| + 1))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hhr : r < 1/2 := by
    dsimp [r]
    rw [← one_div]
    apply (div_lt_iff₀ (by positivity : 0 < 64 * (|B|+1))).2
    linarith [abs_nonneg B]
  obtain ⟨hz, hcz, hh⟩ := overlap_witness r hr hhr
  refine ⟨_, hz, hcz, ?_⟩
  rw [hh]
  have hv : 3 / (32*r) = 6 * (|B| + 1) := by
    dsimp [r]
    field_simp
    ring
  rw [hv]
  linarith [le_abs_self B, abs_nonneg B]


theorem chart_open_on_disk (V : Set ℂ) (hV : V ⊆ disk) (hopen : IsOpen V) :
    IsOpen (chart '' V) := by
  have h := chart_analytic.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected
  rcases h with ⟨c, hc⟩ | h
  · have ha : (0 : ℂ) ∈ disk := by norm_num [disk]
    have hb : (1 / 2 : ℂ) ∈ disk := by norm_num [disk, norm_div]
    have he := chart_inj ha hb ((hc 0 ha).trans (hc _ hb).symm)
    norm_num at he
  · exact h V hV hopen

def chartHomeo : OpenPartialHomeomorph ℂ ℂ :=
  let e := chart_inj.toPartialEquiv chart disk
  OpenPartialHomeomorph.ofContinuousOpenRestrict e
    (fun z hz => (chart_hasDeriv z hz).continuousAt.continuousWithinAt)
    (by
      intro U hU
      obtain ⟨V, hVo, hUV⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hU
      subst U
      change IsOpen (disk.domRestrict chart '' (Subtype.val ⁻¹' V))
      rw [image_domRestrict]
      exact chart_open_on_disk _ inter_subset_right (IsOpen.inter hVo isOpen_ball))
    isOpen_ball

theorem inverse_analytic : AnalyticOnNhd ℂ chartHomeo.symm (chart '' disk) := by
  rintro y ⟨z, hz, rfl⟩
  have hne : chartDeriv z ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (chartDeriv_bounds z hz).1)
  let e : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 (chartDeriv z) hne)
  have he : fderiv ℂ chart z = (e : ℂ →L[ℂ] ℂ) := by
    rw [(chart_hasDeriv z hz).hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    change w * chartDeriv z = chartDeriv z * w
    exact mul_comm _ _
  exact chartHomeo.analyticAt_symm' (i := e) hz (chart_analytic z hz) he

theorem inverse_harmonic : InnerProductSpace.HarmonicOnNhd chartHomeo.symm (chart '' disk) :=
  fun z hz => (inverse_analytic z hz).harmonicAt


theorem second_formula (z : ℂ) (hz : z ∈ disk) :
    ‖deriv (deriv chart) z‖ = (3/32 : ℝ) / Real.sqrt ‖1-z‖ := by
  rw [chart_second z hz, norm_mul, norm_neg, norm_inv, root_norm, div_eq_mul_inv]
  have h : ‖(3 * 32⁻¹ : ℂ)‖ = (3/32 : ℝ) := by norm_num [norm_inv, norm_mul]
  rw [h]
  exact (div_eq_mul_inv _ _).symm

theorem second_on_separated_domain (δ : ℝ) (hδ : 0 < δ) (z : ℂ) (hz : z ∈ disk)
    (h : δ ≤ ‖1-z‖) : ‖deriv (deriv chart) z‖ ≤ (3/32 : ℝ) / Real.sqrt δ := by
  rw [second_formula z hz, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt h)) (by norm_num)

theorem main_proof :
    (∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = disk ∧ e.target = chart '' disk ∧ (e : ℂ → ℂ) = chart ∧
      AnalyticOnNhd ℂ e disk ∧
      InnerProductSpace.HarmonicOnNhd e.symm (chart '' disk)) ∧
    (∀ z ∈ disk, HasDerivAt chart (chartDeriv z) z ∧ 1/4 ≤ factor z ∧ factor z ≤ 2) ∧
    (∀ z ∈ disk, ∀ w ∈ disk,
      ‖chartDeriv z - chartDeriv w‖ ≤ (3/16) * Real.sqrt ‖z-w‖ ∧
      |factor z - factor w| ≤ Real.sqrt ‖z-w‖ ∧
      |(factor z)⁻¹ - (factor w)⁻¹| ≤ 16 * Real.sqrt ‖z-w‖) ∧
    (∀ δ : ℝ, 0 < δ → ∀ z ∈ disk, δ ≤ ‖1-z‖ →
      ‖deriv (deriv chart) z‖ ≤ (3/32 : ℝ) / Real.sqrt δ) ∧
    (∀ r : ℝ, 0 < r → r < 1/2 →
      let z : ℂ := ↑(1 - r^2 : ℝ)
      z ∈ disk ∧ chart z ∈ disk ∧ ‖deriv (deriv chart) z‖ = 3 / (32*r)) ∧
    ∀ B : ℝ, ∃ z ∈ disk, chart z ∈ disk ∧ B < ‖deriv (deriv chart) z‖ := by
  refine ⟨⟨chartHomeo, rfl, rfl, rfl, chart_analytic, inverse_harmonic⟩,
    ?_, ?_, second_on_separated_domain, overlap_witness, second_unbounded⟩
  · intro z hz
    exact ⟨chart_hasDeriv z hz, (metric_bounds z hz).1, (metric_bounds z hz).2⟩
  · intro z hz w hw
    exact ⟨chartDeriv_holder z w hz hw, metric_holder z w hz hw,
      inverse_metric_holder z w hz hw⟩

end
end OMA.S_mo_222966

theorem OMA.solution : type_of% @OMA.S_mo_222966.main :=
  OMA.S_mo_222966.main_proof
