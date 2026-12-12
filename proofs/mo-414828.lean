import OMAStatements.S_mo_414828

-- Crux: Let U(t,x) be the sum over all j : ℕ of
-- f_j(t,x) = (1 / 8)^j exp(-(4^j)^2 (t - 1)) cos(4^j x).
-- For every t,x : ℝ with 1 < t, both ∂t U(t,x) and ∂x² U(t,x) exist
-- and equal the sum over all j : ℕ of -(4^j)^2 f_j(t,x). For every
-- j : ℕ, ∂t U(1 + (16^j)⁻¹,0) ≤ -(2^j) / exp(1).
-- For every X = (t,x) on the sphere of radius 1 centered at (2,0),
-- U(t,x) equals U(1 + ‖X - (1,0)‖² / 2,x), and the latter expression
-- defines a C¹ function on all of SpaceTime 1.

open Filter Topology Set Metric
open OMA.S_mo_414828
open scoped RealInnerProductSpace ContDiff

namespace HeatDisk

noncomputable section

private abbrev E := SpaceTime 1
private abbrev W := Space 1

private def axis (t : ℝ) : E := WithLp.toLp 2 (t, 0)
private def bottom : E := axis 1
private def center : E := axis 2
private def disk : Set E := ball center 1

private def timeL : E →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ W
private def coord : W →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
private def spaceL : E →L[ℝ] ℝ := coord.comp (WithLp.sndL 2 ℝ ℝ W)

@[simp] private theorem timeL_apply (X : E) : timeL X = X.fst := rfl
@[simp] private theorem coord_apply (x : W) : coord x = x 0 := rfl
@[simp] private theorem spaceL_apply (X : E) : spaceL X = X.snd 0 := rfl
@[simp] private theorem axis_fst (t : ℝ) : (axis t).fst = t := rfl
@[simp] private theorem axis_snd (t : ℝ) : (axis t).snd = 0 := rfl

private theorem axis_continuous : Continuous axis := by
  exact (WithLp.prod_continuous_toLp 2 ℝ W).comp (continuous_id.prodMk continuous_const)

private theorem axis_dist (t s : ℝ) : dist (axis t) (axis s) = |t - s| := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
  simp [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]

private theorem disk_frontier : frontier disk = sphere center 1 :=
  frontier_ball center one_ne_zero

private theorem disk_time (X : E) (hX : X ∈ disk) : 1 < X.fst := by
  have hnorm : ‖X - center‖ < 1 := by simpa [disk, dist_eq_norm] using hX
  have h := (WithLp.norm_fst_le ℝ (X - center)).trans_lt hnorm
  change ‖X.fst - 2‖ < 1 at h
  rw [Real.norm_eq_abs, abs_lt] at h
  linarith [h.1]

private theorem boundary_time (X : E) (hX : X ∈ frontier disk) :
    X.fst - 1 = ‖X - bottom‖ ^ 2 / 2 := by
  have hnorm : ‖X - center‖ = 1 := by
    simpa [disk_frontier, dist_eq_norm] using hX
  have h := WithLp.prod_norm_sq_eq_of_L2 (X - center)
  rw [hnorm] at h
  change (1 : ℝ) ^ 2 = ‖X.fst - 2‖ ^ 2 + ‖X.snd - 0‖ ^ 2 at h
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change X.fst - 1 = (‖X.fst - 1‖ ^ 2 + ‖X.snd - 0‖ ^ 2) / 2
  simp only [Real.norm_eq_abs, sq_abs, sub_zero] at h ⊢
  nlinarith

private theorem disk_boundary : HasC2BoundaryWithBoundedMeanCurvature disk := by
  let ρ : E → ℝ := fun X => ‖X - center‖ ^ 2 - 1
  have hρ : ContDiff ℝ 2 ρ :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  have hgrad : gradient ρ = fun X => (2 : ℝ) • (X - center) := by
    apply gradient_eq
    intro X
    apply (hasGradientAt_iff_hasFDerivAt).2
    have hd : HasFDerivAt ρ ((2 : ℝ) • innerSL ℝ (X - center)) X := by
      simpa only [ContinuousLinearMap.comp_id, id_eq, ← Nat.cast_smul_eq_nsmul ℝ,
        Nat.cast_ofNat] using (((hasFDerivAt_id X).sub_const center).norm_sq.sub_const (1 : ℝ))
    rw [show InnerProductSpace.toDual ℝ E ((2 : ℝ) • (X - center)) =
      (2 : ℝ) • innerSL ℝ (X - center) by rw [map_smul]; rfl]
    exact hd
  have hn : ∀ X ∈ frontier disk, ‖X - center‖ = 1 := by
    intro X hX
    simpa [disk_frontier, dist_eq_norm] using hX
  have hne : ∀ X ∈ frontier disk, gradient ρ X ≠ 0 := by
    intro X hX
    rw [hgrad]
    exact smul_ne_zero (by norm_num) (by intro hh; have he := hn X hX; simp [hh] at he)
  have hnormal : ContDiffOn ℝ 2 (unitNormal ρ) ({center}ᶜ : Set E) := by
    intro X hX
    have hg : ContDiffAt ℝ 2 (gradient ρ) X := by
      rw [hgrad]
      have hc : ContDiff ℝ 2 (fun _ : E => (2 : ℝ)) := contDiff_const
      exact (hc.smul (contDiff_id.sub (contDiff_const (c := center)))).contDiffAt
    have hnz : gradient ρ X ≠ 0 := by
      rw [hgrad]
      exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr hX)
    exact (((hg.norm ℝ hnz).inv (norm_ne_zero_iff.mpr hnz)).smul hg).contDiffWithinAt
  let tr : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ E A.toLinearMap
      map_add' := by intro A B; simp
      map_smul' := by intro r A; simp }
  have htr : Continuous fun A : E →L[ℝ] E => tr A :=
    tr.toContinuousLinearMap.continuous
  have hcont : ContinuousOn
      (fun X => |tr (fderiv ℝ (unitNormal ρ) X)|) (frontier disk) := by
    refine (htr.comp_continuousOn
      (hnormal.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl (by norm_num))).abs.mono ?_
    intro X hX hcen
    have he : X = center := hcen
    simpa [he] using hn X hX
  have hc : IsCompact (frontier disk) := by
    rw [disk_frontier]
    exact isCompact_sphere _ _
  obtain ⟨C, hC⟩ := (hc.image_of_continuousOn hcont).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun X hX => ⟨ρ, hρ.contDiffAt, ?_, hne X hX, ?_, ?_⟩⟩
  · simp [ρ, hn X hX]
  · filter_upwards with Y
    change dist Y center < 1 ↔ ‖Y - center‖ ^ 2 - 1 < 0
    rw [dist_eq_norm, sub_neg]
    constructor <;> intro h <;> nlinarith [norm_nonneg (Y - center)]
  · exact (hC ⟨X, hX, rfl⟩).trans (le_max_left _ _)

private def amp (j : ℕ) : ℝ := (1 / 8 : ℝ) ^ j
private def freq (j : ℕ) : ℝ := (4 : ℝ) ^ j
private def weight (j : ℕ) (s : ℝ) : ℝ :=
  amp j * Real.exp (-(freq j)^2 * s)
private def mode (j : ℕ) (s x : ℝ) : ℝ :=
  weight j s * Real.cos (freq j * x)
private def modeT (j : ℕ) (s x : ℝ) : ℝ := -(freq j)^2 * mode j s x
private def modeX (j : ℕ) (s x : ℝ) : ℝ :=
  -(freq j) * weight j s * Real.sin (freq j * x)

private def sol (s x : ℝ) : ℝ := ∑' j, mode j s x
private def u (X : E) : ℝ := sol (timeL X - 1) (spaceL X)
private def rad (X : E) : ℝ := ‖X - bottom‖ ^ 2 / 2
private def φ (X : E) : ℝ := sol (rad X) (spaceL X)

private theorem amp_pos (j : ℕ) : 0 < amp j := by unfold amp; positivity
private theorem freq_pos (j : ℕ) : 0 < freq j := by unfold freq; positivity
private theorem freq_ge (j : ℕ) : 1 ≤ freq j := by
  exact one_le_pow₀ (by norm_num) (n := j)

private theorem amp_freq (j : ℕ) : amp j * freq j = (1 / 2 : ℝ) ^ j := by
  rw [amp, freq, ← mul_pow]
  norm_num

private theorem amp_freq_sq (j : ℕ) : amp j * freq j ^ 2 = (2 : ℝ) ^ j := by
  rw [amp, freq, ← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
  norm_num

private theorem amp_summable : Summable amp :=
  summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 8 : ℝ)‖ < 1)

private theorem half_summable : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
  summable_geometric_of_norm_lt_one (by norm_num)

private theorem exp_bound {q : ℝ} (hq : 0 ≤ q) :
    Real.exp (-q) ≤ 1 := by simpa using (Real.exp_le_exp.mpr (neg_nonpos.mpr hq))

private theorem norm_mode (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    ‖mode j s x‖ ≤ amp j := by
  rw [mode, weight, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (amp_pos _),
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  calc
    amp j * Real.exp (-(freq j)^2 * s) * |Real.cos (freq j * x)|
        ≤ amp j * Real.exp (-(freq j)^2 * s) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (mul_nonneg (amp_pos _).le (Real.exp_pos _).le)
    _ ≤ amp j := by
      rw [mul_one]
      apply mul_le_of_le_one_right (amp_pos _).le
      simpa only [neg_mul] using exp_bound (mul_nonneg (sq_nonneg (freq j)) hs)

private theorem exp_mul_bound {q : ℝ} (hq : 0 ≤ q) :
    q * Real.exp (-q) ≤ 1 := by
  calc
    q * Real.exp (-q) ≤ Real.exp q * Real.exp (-q) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp q]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem weight_bound (j : ℕ) {s d : ℝ} (hd : 0 < d) (hs : d ≤ s) :
    freq j ^ 2 * weight j s ≤ amp j * d⁻¹ := by
  have hq := exp_mul_bound (mul_nonneg (sq_nonneg (freq j)) hd.le)
  have he : Real.exp (-(freq j)^2 * s) ≤ Real.exp (-(freq j)^2 * d) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (freq j))]
  have h : freq j ^ 2 * Real.exp (-(freq j)^2 * s) ≤ d⁻¹ := by
    rw [← one_div, le_div_iff₀ hd]
    calc
      (freq j ^ 2 * Real.exp (-(freq j)^2 * s)) * d =
          (freq j ^ 2 * d) * Real.exp (-(freq j)^2 * s) := by ring
      _ ≤ (freq j ^ 2 * d) * Real.exp (-(freq j)^2 * d) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg _) hd.le)
      _ ≤ 1 := by simpa only [neg_mul] using hq
  unfold weight
  calc
    freq j ^ 2 * (amp j * Real.exp (-(freq j)^2 * s))
        = amp j * (freq j ^ 2 * Real.exp (-(freq j)^2 * s)) := by ring
    _ ≤ amp j * d⁻¹ := mul_le_mul_of_nonneg_left h (amp_pos _).le

private theorem modeT_le (j : ℕ) {s d : ℝ} (hd : 0 < d) (hs : d ≤ s) (x : ℝ) :
    ‖modeT j s x‖ ≤ amp j * d⁻¹ := by
  have hw : 0 ≤ weight j s := mul_nonneg (amp_pos _).le (Real.exp_pos _).le
  rw [modeT, mode, norm_mul, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hw, Real.norm_eq_abs, ← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hw) (Real.abs_cos_le_one _)).trans
    (weight_bound j hd hs)

private theorem modeX_le (j : ℕ) {s d : ℝ} (hd : 0 < d) (hs : d ≤ s) (x : ℝ) :
    ‖modeX j s x‖ ≤ amp j * d⁻¹ := by
  have hw : 0 ≤ weight j s := mul_nonneg (amp_pos _).le (Real.exp_pos _).le
  rw [modeX, norm_mul, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (freq_pos _),
    Real.norm_eq_abs, abs_of_nonneg hw, Real.norm_eq_abs]
  calc
    freq j * weight j s * |Real.sin (freq j * x)| ≤ freq j * weight j s :=
      mul_le_of_le_one_right (mul_nonneg (freq_pos _).le hw) (Real.abs_sin_le_one _)
    _ ≤ freq j ^ 2 * weight j s := by
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr (freq_ge j)) (freq_pos j).le]
    _ ≤ amp j * d⁻¹ := weight_bound j hd hs

private theorem modeX_le_global (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    ‖modeX j s x‖ ≤ (1 / 2 : ℝ) ^ j := by
  have hw : 0 ≤ weight j s := mul_nonneg (amp_pos _).le (Real.exp_pos _).le
  have hw' : weight j s ≤ amp j := by
    apply mul_le_of_le_one_right (amp_pos _).le
    simpa only [neg_mul] using exp_bound (mul_nonneg (sq_nonneg (freq j)) hs)
  rw [modeX, norm_mul, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (freq_pos _),
    Real.norm_eq_abs, abs_of_nonneg hw, Real.norm_eq_abs, ← amp_freq, mul_comm (amp j)]
  exact (mul_le_of_le_one_right (mul_nonneg (freq_pos _).le hw) (Real.abs_sin_le_one _)).trans
    (mul_le_mul_of_nonneg_left hw' (freq_pos _).le)

private theorem c1Sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} (hS : IsOpen S) (hc : IsPreconnected S)
    {f : ℕ → F → ℝ} {D : ℕ → F → F →L[ℝ] ℝ} {M : ℕ → ℝ}
    (hf : ∀ j X, X ∈ S → HasFDerivAt (f j) (D j X) X)
    (hD : ∀ j, ContinuousOn (D j) S)
    (hM : Summable M) (hb : ∀ j X, X ∈ S → ‖D j X‖ ≤ M j)
    (hs : ∀ X ∈ S, Summable fun j => f j X) :
    (∀ X ∈ S, HasFDerivAt (fun Y => ∑' j, f j Y) (∑' j, D j X) X) ∧
      ContDiffOn ℝ 1 (fun X => ∑' j, f j X) S := by
  have hd : ∀ X ∈ S, HasFDerivAt (fun Y => ∑' j, f j Y) (∑' j, D j X) X :=
    fun X hX => hasFDerivAt_tsum_of_isPreconnected hM hS hc hf hb hX (hs X hX) hX
  refine ⟨hd, ?_⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨fun X hX => (hd X hX).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_tsum hD hM hb).congr (fun X hX => (hd X hX).fderiv)

private theorem mode_hasFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) {f g : F → ℝ} {F₁ G₁ : F →L[ℝ] ℝ} {X : F}
    (hf : HasFDerivAt f F₁ X) (hg : HasFDerivAt g G₁ X) :
    HasFDerivAt (fun Y => mode j (f Y) (g Y))
      (modeT j (f X) (g X) • F₁ + modeX j (f X) (g X) • G₁) X := by
  have h := (((hf.const_mul (-(freq j)^2)).exp).const_mul (amp j)).mul
    ((hg.const_mul (freq j)).cos)
  change HasFDerivAt (fun Y => mode j (f Y) (g Y)) _ X at h
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro Y
  simp [modeT, modeX, mode, weight, smul_eq_mul]
  ring


private theorem modeT_rad_le (j : ℕ) (X : E) :
    ‖modeT j (rad X) (spaceL X)‖ * ‖X - bottom‖ ≤ (1 / 2 : ℝ) ^ j := by
  let r := ‖X - bottom‖
  let q := freq j * r
  have hr : 0 ≤ r := norm_nonneg _
  have hq : q * Real.exp (-(q ^ 2 / 2)) ≤ 1 := by
    calc
      q * Real.exp (-(q ^ 2 / 2)) ≤ Real.exp (q ^ 2 / 2) * Real.exp (-(q ^ 2 / 2)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (q ^ 2 / 2), sq_nonneg (q - 1)]
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hW : 0 ≤ weight j (rad X) := mul_nonneg (amp_pos _).le (Real.exp_pos _).le
  rw [modeT, mode, norm_mul, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hW, Real.norm_eq_abs]
  calc
    freq j ^ 2 * (weight j (rad X) * |Real.cos (freq j * spaceL X)|) * r
        ≤ freq j ^ 2 * weight j (rad X) * r := by
          gcongr
          exact mul_le_of_le_one_right hW (Real.abs_cos_le_one _)
    _ = (amp j * freq j) * (q * Real.exp (-(q ^ 2 / 2))) := by
      unfold weight rad q r
      rw [show -(freq j)^2 * (‖X - bottom‖ ^ 2 / 2) =
        -((freq j * ‖X - bottom‖) ^ 2 / 2) by ring]
      ring
    _ ≤ (1 / 2 : ℝ) ^ j := by
      rw [← amp_freq]
      exact mul_le_of_le_one_right (mul_nonneg (amp_pos _).le (freq_pos _).le) hq

private theorem rad_hasFDeriv (X : E) : HasFDerivAt rad (innerSL ℝ (X - bottom)) X := by
  have h₁ : HasFDerivAt (fun Y : E => ‖Y - bottom‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (X - bottom)) X := by
    simpa only [ContinuousLinearMap.comp_id, id_eq, ← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_ofNat] using ((hasFDerivAt_id X).sub_const bottom).norm_sq
  have h₂ := h₁.mul_const (1 / 2 : ℝ)
  rw [show rad = (fun Y : E => ‖Y - bottom‖ ^ 2 * (2 : ℝ)⁻¹) by
    funext Y
    simp only [rad, div_eq_mul_inv]]
  simpa only [one_div, smul_smul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, one_smul] using h₂

private theorem weight_continuous {F : Type*} [TopologicalSpace F]
    (j : ℕ) {s : F → ℝ} (hs : Continuous s) :
    Continuous fun X => weight j (s X) := by
  unfold weight
  fun_prop

private theorem mode_continuous {F : Type*} [TopologicalSpace F]
    (j : ℕ) {s x : F → ℝ} (hs : Continuous s) (hx : Continuous x) :
    Continuous fun X => mode j (s X) (x X) :=
  (weight_continuous j hs).mul (by fun_prop)

private theorem modeT_continuous {F : Type*} [TopologicalSpace F]
    (j : ℕ) {s x : F → ℝ} (hs : Continuous s) (hx : Continuous x) :
    Continuous fun X => modeT j (s X) (x X) :=
  continuous_const.mul (mode_continuous j hs hx)

private theorem modeX_continuous {F : Type*} [TopologicalSpace F]
    (j : ℕ) {s x : F → ℝ} (hs : Continuous s) (hx : Continuous x) :
    Continuous fun X => modeX j (s X) (x X) :=
  (continuous_const.mul (weight_continuous j hs)).mul (by fun_prop)

private theorem rad_continuous : Continuous rad := by
  unfold rad
  fun_prop

private theorem smooth_boundary_data : ContDiff ℝ 1 φ := by
  let D (j : ℕ) (X : E) : E →L[ℝ] ℝ :=
    modeT j (rad X) (spaceL X) • innerSL ℝ (X - bottom) +
      modeX j (rad X) (spaceL X) • spaceL
  rw [← contDiffOn_univ]
  apply (c1Sum (D := D) (M := fun j => (1 / 2 : ℝ) ^ j * (1 + ‖spaceL‖))
    isOpen_univ isPreconnected_univ (fun j X _ =>
      mode_hasFDeriv j (rad_hasFDeriv X) spaceL.hasFDerivAt) ?_
      (half_summable.mul_right _) ?_ ?_).2
  · intro j
    apply Continuous.continuousOn
    exact ((modeT_continuous j rad_continuous spaceL.continuous).smul
      ((innerSL ℝ (E := E)).continuous.comp (continuous_id.sub continuous_const))).add
      ((modeX_continuous j rad_continuous spaceL.continuous).smul continuous_const)
  · intro j X _
    calc
      ‖D j X‖ ≤ ‖modeT j (rad X) (spaceL X)‖ * ‖X - bottom‖ +
          ‖modeX j (rad X) (spaceL X)‖ * ‖spaceL‖ := by
        simpa only [D, norm_smul, innerSL_apply_norm] using
          norm_add_le (modeT j (rad X) (spaceL X) • innerSL ℝ (X - bottom))
            (modeX j (rad X) (spaceL X) • spaceL)
      _ ≤ (1 / 2 : ℝ) ^ j * (1 + ‖spaceL‖) := by
        rw [mul_add, mul_one]
        exact add_le_add (modeT_rad_le j X)
          (mul_le_mul_of_nonneg_right (modeX_le_global j (by unfold rad; positivity) _)
            (norm_nonneg _))
  · intro X _
    exact Summable.of_norm_bounded amp_summable
      (fun j => norm_mode j (by unfold rad; positivity) (spaceL X))

private def dmode (j : ℕ) (X : E) : E →L[ℝ] ℝ :=
  modeT j (timeL X - 1) (spaceL X) • timeL +
    modeX j (timeL X - 1) (spaceL X) • spaceL

private def strip (d : ℝ) : Set E := timeL ⁻¹' Ioi (1 + d)

private theorem strip_open (d : ℝ) : IsOpen (strip d) := isOpen_Ioi.preimage timeL.continuous

private theorem dmode_bound {d : ℝ} (hd : 0 < d) (j : ℕ) (X : E) (hX : X ∈ strip d) :
    ‖dmode j X‖ ≤ amp j * (d⁻¹ * (‖timeL‖ + ‖spaceL‖)) := by
  have h : d ≤ timeL X - 1 := by
    change 1 + d < timeL X at hX
    linarith
  calc
    ‖dmode j X‖ ≤ ‖modeT j (timeL X - 1) (spaceL X)‖ * ‖timeL‖ +
        ‖modeX j (timeL X - 1) (spaceL X)‖ * ‖spaceL‖ := by
      simpa only [dmode, norm_smul] using norm_add_le
        (modeT j (timeL X - 1) (spaceL X) • timeL)
        (modeX j (timeL X - 1) (spaceL X) • spaceL)
    _ ≤ (amp j * d⁻¹) * ‖timeL‖ + (amp j * d⁻¹) * ‖spaceL‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (modeT_le j hd h _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (modeX_le j hd h _) (norm_nonneg _))
    _ = _ := by ring

private theorem u_strip {d : ℝ} (hd : 0 < d) :
    (∀ X ∈ strip d, HasFDerivAt u (∑' j, dmode j X) X) ∧ ContDiffOn ℝ 1 u (strip d) := by
  apply c1Sum (strip_open d) ((convex_Ioi (1 + d)).linear_preimage timeL.toLinearMap).isPreconnected
    (fun j X _ => mode_hasFDeriv j (timeL.hasFDerivAt.sub_const 1) spaceL.hasFDerivAt) ?_
      (amp_summable.mul_right (d⁻¹ * (‖timeL‖ + ‖spaceL‖))) (dmode_bound hd) ?_
  · intro j
    have ht : Continuous fun X => timeL X - 1 := timeL.continuous.sub continuous_const
    exact (((modeT_continuous j ht spaceL.continuous).smul continuous_const).add
      ((modeX_continuous j ht spaceL.continuous).smul continuous_const)).continuousOn
  · intro X hX
    change 1 + d < timeL X at hX
    exact Summable.of_norm_bounded amp_summable (fun j => norm_mode j (by linarith) _)

private theorem u_at (X : E) (hX : 1 < timeL X) :
    HasFDerivAt u (∑' j, dmode j X) X ∧ ContDiffAt ℝ 1 u X := by
  let d := (timeL X - 1) / 2
  have hd : 0 < d := div_pos (sub_pos.mpr hX) (by norm_num)
  have hXd : X ∈ strip d := by change 1 + (timeL X - 1) / 2 < timeL X; linarith
  exact ⟨(u_strip hd).1 X hXd, (u_strip hd).2.contDiffAt ((strip_open d).mem_nhds hXd)⟩

private theorem u_fderiv_time (X : E) (hX : 1 < timeL X) :
    fderiv ℝ u X bottom = ∑' j, modeT j (timeL X - 1) (spaceL X) := by
  rw [(u_at X hX).1.fderiv]
  let d := (timeL X - 1) / 2
  have hd : 0 < d := div_pos (sub_pos.mpr hX) (by norm_num)
  have hXd : X ∈ strip d := by change 1 + (timeL X - 1) / 2 < timeL X; linarith
  have hs : Summable fun j => dmode j X :=
    Summable.of_norm_bounded (amp_summable.mul_right _)
      (fun j => dmode_bound hd j X hXd)
  calc
    (∑' j, dmode j X) bottom = ∑' j, dmode j X bottom :=
      (ContinuousLinearMap.apply ℝ ℝ bottom).map_tsum hs
    _ = _ := by
      apply tsum_congr
      intro j
      simp [dmode, bottom, smul_eq_mul]


private theorem spatial_derivatives (s : ℝ) (hs : 0 < s) :
    ContDiff ℝ 2 (sol s) ∧
      ∀ x, iteratedDeriv 2 (sol s) x = ∑' j, modeT j s x := by
  let g (x : ℝ) : ℝ := ∑' j, modeX j s x
  have h₁ (j : ℕ) (x : ℝ) : HasDerivAt (mode j s) (modeX j s x) x := by
    have h := (((hasDerivAt_id x).const_mul (freq j)).cos).const_mul (weight j s)
    change HasDerivAt (mode j s) (weight j s * (-Real.sin (freq j * x) * (freq j * 1))) x at h
    rwa [show weight j s * (-Real.sin (freq j * x) * (freq j * 1)) =
      modeX j s x by unfold modeX; ring] at h
  have h₂ (j : ℕ) (x : ℝ) : HasDerivAt (modeX j s) (modeT j s x) x := by
    have h := (((hasDerivAt_id x).const_mul (freq j)).sin).const_mul
      (-(freq j) * weight j s)
    change HasDerivAt (modeX j s)
      ((-(freq j) * weight j s) * (Real.cos (freq j * x) * (freq j * 1))) x at h
    rwa [show (-(freq j) * weight j s) * (Real.cos (freq j * x) * (freq j * 1)) =
      modeT j s x by unfold modeT mode; ring] at h
  have d₁ (x : ℝ) : HasDerivAt (sol s) (g x) x :=
    hasDerivAt_tsum (amp_summable.mul_right _) h₁ (fun j y => modeX_le j hs le_rfl y)
      (Summable.of_norm_bounded amp_summable (fun j => norm_mode j hs.le 0)) x
  have d₂ (x : ℝ) : HasDerivAt g (∑' j, modeT j s x) x :=
    hasDerivAt_tsum (amp_summable.mul_right _) h₂ (fun j y => modeT_le j hs le_rfl y)
      (Summable.of_norm_bounded (amp_summable.mul_right _)
        (fun j => modeX_le j hs le_rfl 0)) x
  have hg : deriv (sol s) = g := funext fun x => (d₁ x).deriv
  have ht : deriv g = fun x => ∑' j, modeT j s x := funext fun x => (d₂ x).deriv
  constructor
  · rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hg]
    refine ⟨fun x => (d₁ x).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv, ht]
    exact ⟨fun x => (d₂ x).differentiableAt, continuous_tsum
      (fun j => modeT_continuous j continuous_const continuous_id)
      (amp_summable.mul_right _) (fun j x => modeT_le j hs le_rfl x)⟩
  · intro x
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hg, ht]

private theorem space_laplacian {s : ℝ} (hs : 0 < s) (y : W) :
    Laplacian.laplacian ((sol s) ∘ coord) y = ∑' j, modeT j s (coord y) := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [Fin.sum_univ_one]
  rw [coord.iteratedFDeriv_comp_right (spatial_derivatives s hs).1 y (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have he : (fun i : Fin 2 => coord (![e 0, e 0] i)) = fun _ => 1 := by
    funext i
    fin_cases i <;> simp [e]
  rw [he, ← iteratedDeriv_eq_iteratedFDeriv]
  exact (spatial_derivatives s hs).2 (coord y)

private def axisL : ℝ →L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ℝ W)

private theorem time_hasDeriv (X : E) (hx : 1 < X.fst) :
    HasDerivAt (fun t : ℝ => u (WithLp.toLp 2 (t, X.snd)))
      (∑' j, modeT j (X.fst - 1) (X.snd 0)) X.fst := by
  have heq (t : ℝ) : axisL t + WithLp.toLp 2 (0, X.snd) = WithLp.toLp 2 (t, X.snd) := by
    change WithLp.toLp 2 (t + 0, 0 + X.snd) = _
    simp
  have hl : HasDerivAt (fun t : ℝ => WithLp.toLp 2 (t, X.snd)) bottom X.fst := by
    have H := (axisL.hasFDerivAt (x := X.fst)).hasDerivAt.add_const
      (WithLp.toLp 2 ((0 : ℝ), X.snd))
    simp only [heq, show axisL 1 = bottom from rfl] at H
    exact H
  have h := (u_at X hx).1.comp_hasDerivAt_of_eq X.fst hl
    (show X = WithLp.toLp 2 (X.fst, X.snd) by rfl)
  rwa [← (u_at X hx).1.fderiv, u_fderiv_time X hx] at h

private theorem caloric : IsCaloricOn u disk := by
  refine ⟨fun X hX => (u_at X (disk_time X hX)).2.contDiffWithinAt, ?_⟩
  intro X hX
  let s := X.fst - 1
  have hs : 0 < s := sub_pos.mpr (disk_time X hX)
  change ContDiffAt ℝ 2 ((sol s) ∘ coord) X.snd ∧ _
  refine ⟨((spatial_derivatives s hs).1.comp coord.contDiff).contDiffAt, ?_⟩
  change deriv (fun t => u (WithLp.toLp 2 (t, X.snd))) X.fst =
    Laplacian.laplacian ((sol s) ∘ coord) X.snd
  rw [(time_hasDeriv X (disk_time X hX)).deriv, space_laplacian hs]
  rfl


private theorem boundary_data (X : E) (hX : X ∈ frontier disk) :
    Tendsto u (𝓝[disk] X) (𝓝 (φ X)) := by
  have hc : ContinuousOn u (timeL ⁻¹' Ici 1) := by
    exact continuousOn_tsum
      (fun j => (mode_continuous j (timeL.continuous.sub continuous_const) spaceL.continuous).continuousOn)
      amp_summable (fun j Y hY => norm_mode j (sub_nonneg.mpr hY) _)
  have ht : timeL X - 1 = rad X := boundary_time X hX
  have hX' : X ∈ timeL ⁻¹' Ici 1 := by
    change 1 ≤ timeL X
    have : 0 ≤ rad X := by unfold rad; positivity
    linarith
  have hval : u X = φ X := by simp only [u, φ, ht]
  rw [← hval]
  exact (hc X hX').mono (fun Y hY => (disk_time Y hY).le)

private def sample (j : ℕ) : E := axis (1 + (1 / 16 : ℝ) ^ j)

private theorem sample_mem (j : ℕ) : sample j ∈ disk := by
  change dist (axis (1 + (1 / 16 : ℝ) ^ j)) (axis 2) < 1
  rw [axis_dist, abs_lt]
  have h₁ : 0 < (1 / 16 : ℝ) ^ j := by positivity
  have h₂ : (1 / 16 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

private theorem sample_tendsto : Tendsto sample atTop (𝓝[disk] bottom) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall sample_mem⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 16 : ℝ)) (by norm_num : (1 / 16 : ℝ) < 1)
  have ht' : Tendsto (fun j => 1 + (1 / 16 : ℝ) ^ j) atTop (𝓝 1) := by
    simpa only [add_zero] using ht.const_add 1
  exact (axis_continuous.continuousAt (x := (1 : ℝ))).tendsto.comp ht'

private theorem sample_gradient (j : ℕ) :
    timeL (gradient u (sample j)) ≤ -(2 : ℝ)^j * Real.exp (-1) := by
  have htime : 1 < timeL (sample j) := disk_time _ (sample_mem j)
  have hs : timeL (sample j) - 1 = (1 / 16 : ℝ)^j := by simp [sample]
  have hx : spaceL (sample j) = 0 := by simp [sample]
  have heq : timeL (gradient u (sample j)) =
      ∑' i, modeT i ((1 / 16 : ℝ)^j) 0 := by
    rw [← hs, ← hx, ← u_fderiv_time _ htime]
    calc
      timeL (gradient u (sample j)) = ⟪gradient u (sample j), bottom⟫ := by
        rw [WithLp.prod_inner_apply]
        change (gradient u (sample j)).fst =
          ⟪(gradient u (sample j)).fst, (1 : ℝ)⟫ + ⟪(gradient u (sample j)).snd, (0 : W)⟫
        simp [Real.inner_apply]
      _ = _ := inner_gradient_left
  rw [heq]
  have hp : 0 < (1 / 16 : ℝ) ^ j := by positivity
  have hsum : Summable (fun i => modeT i ((1 / 16 : ℝ)^j) 0) :=
    Summable.of_norm_bounded (amp_summable.mul_right _) (fun i => modeT_le i hp le_rfl 0)
  have hn (i : ℕ) : 0 ≤ -modeT i ((1 / 16 : ℝ)^j) 0 := by
    simp only [modeT, mode, mul_zero, Real.cos_zero, mul_one, neg_mul, neg_neg, weight]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (amp_pos _).le (Real.exp_pos _).le)
  have hle := hsum.neg.le_tsum j (fun i _ => hn i)
  have hm : (∑' i, modeT i ((1 / 16 : ℝ)^j) 0) ≤ modeT j ((1 / 16 : ℝ)^j) 0 := by
    rw [tsum_neg] at hle
    linarith
  apply hm.trans_eq
  have hprod : freq j ^ 2 * (1 / 16 : ℝ)^j = 1 := by
    rw [freq, ← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    norm_num
  simp only [modeT, mode, mul_zero, Real.cos_zero, mul_one, weight, neg_mul, hprod]
  rw [← amp_freq_sq]
  ring

private theorem no_gradient_limit (v : E) :
    ¬ Tendsto (gradient u) (𝓝[disk] bottom) (𝓝 v) := by
  intro hv
  have hconv : Tendsto (fun j => timeL (gradient u (sample j))) atTop (𝓝 (timeL v)) :=
    timeL.continuous.continuousAt.tendsto.comp (hv.comp sample_tendsto)
  have hlo : ∀ᶠ j in atTop, timeL v - 1 < timeL (gradient u (sample j)) :=
    hconv.eventually (lt_mem_nhds (sub_lt_self _ zero_lt_one))
  have hpow : ∀ᶠ j : ℕ in atTop, (1 - timeL v) / Real.exp (-1) ≤ (2 : ℝ) ^ j :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop _
  obtain ⟨j, hj, hj'⟩ := (hlo.and hpow).exists
  have hm := (div_le_iff₀ (Real.exp_pos (-1))).mp hj'
  linarith [sample_gradient j]


end

end HeatDisk

open HeatDisk

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414828.main) := by
  intro h
  have hb : bottom ∈ frontier disk := by
    rw [disk_frontier]
    change dist (axis 1) (axis 2) = 1
    rw [axis_dist]
    norm_num
  obtain ⟨v, hv⟩ := h 1 (by decide) disk isOpen_ball (isConnected_ball (by norm_num))
    isBounded_ball (fun X hX => by linarith [disk_time X hX]) disk_boundary φ u
    smooth_boundary_data.contDiffOn caloric (fun X hX => boundary_data X hX.1) bottom hb
  exact no_gradient_limit v hv
