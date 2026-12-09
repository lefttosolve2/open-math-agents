import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1
import Mathlib

/-!
# Parabolic Scaling Normalization (`∀ T > 0` to `T = 1`) and 3D Sobolev Embedding `H³(ℝ³) ↪ L∞(ℝ³)` for Escauriaza-Seregin-Sverak

We reduce `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1.H1`
(Escauriaza-Seregin-Sverak conditional regularity on `ℝ³` over all short horizons `0 < T ≤ 1`)
to two unit-horizon (`T = 1` ONLY) `H^m(ℝ³)` regularity hypotheses:
1. `H1`: Critical `L³(ℝ³) → H¹(ℝ³)` enstrophy bound on `[0, 1)`.
2. `H2`: Higher-order `H¹(ℝ³) → H³(ℝ³)` persistence on `[0, 1)`.

What this file proves unconditionally from scratch in Mathlib (zero `sorry`, standard axioms only):
1. **3D Sobolev Embedding on all of `ℝ³` (`sobolev_H3_R3`)**:
   Combining the unit-cube 3D FTC embedding (`sobolev_H3_unitCube`) on translated cubes `x + [0, 1]³`
   with translation invariance of `iteratedFDeriv` and Lebesgue measure on `ℝ³` yields the explicit
   global bound
   `‖w x‖² ≤ 20 * (C₀² + C₁² + C₂² + C₃²)`
   whenever `eLpNorm (iteratedFDeriv ℝ m w) 2 volume ≤ ENNReal.ofReal C_m` (`m = 0, 1, 2, 3`).
2. **Exact Parabolic Scaling Invariance on `ℝ³` (`parabolic_rescale_ns_solution`)**:
   For any `T > 0` with `λ = √T`, the rescaled triple
   `ũ₀(x) = λ • u₀(λ • x)`, `ṽ(x, s) = λ • v(λ • x, T * s)`, `p̃(x, s) = T * p(λ • x, T * s)`
   preserves `InitialVelocityConditionDecay` (including rapid decay for all `m : ℕ` and `K : ℝ`),
   solves the unit-viscosity incompressible Navier-Stokes PDE on `ℝ³ × [0, 1)` (all four PDE terms
   scale by `λ³`), preserves smoothness and local `H^m(ℝ³)` bounds, and preserves the critical
   `L³(ℝ³)` norm **identically** (`eLpNorm (ṽ · s) 3 volume = eLpNorm (v · (T * s)) 3 volume`).
3. **Complete Horizon Normalization (`T ≤ 1` → `T = 1`) and `L∞` Closure**:
   Recovers `‖v y t‖ ≤ M̃ / √T` on `ℝ³ × [0, T)` from `H1` + `H2` on `[0, 1)` via `sobolev_H3_R3`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian Pointwise

section Sobolev

private abbrev unitCube : Set ℝ³ := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}

private def pt (x0 x1 x2 : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![x0, x1, x2]

private lemma pt_apply_0 (x0 x1 x2 : ℝ) : pt x0 x1 x2 0 = x0 := rfl
private lemma pt_apply_1 (x0 x1 x2 : ℝ) : pt x0 x1 x2 1 = x1 := rfl
private lemma pt_apply_2 (x0 x1 x2 : ℝ) : pt x0 x1 x2 2 = x2 := rfl

private lemma pt_eq_add_single_0 (x0 y0 x1 x2 : ℝ) :
    pt x0 x1 x2 = pt y0 x1 x2 + (x0 - y0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [pt, EuclideanSpace.single, PiLp.single_apply]

private lemma pt_eq_add_single_1 (x0 x1 y1 x2 : ℝ) :
    pt x0 x1 x2 = pt x0 y1 x2 + (x1 - y1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [pt, EuclideanSpace.single, PiLp.single_apply]

private lemma pt_eq_add_single_2 (x0 x1 x2 y2 : ℝ) :
    pt x0 x1 x2 = pt x0 x1 y2 + (x2 - y2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [pt, EuclideanSpace.single, PiLp.single_apply]

private lemma continuous_pt : Continuous (fun p : ℝ × (ℝ × ℝ) => pt p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma norm_le_intervalIntegral_add_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hg : ContDiff ℝ 1 g) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖g y‖ ≤ (∫ x in (0 : ℝ)..1, ‖g x‖) + (∫ t in (0 : ℝ)..1, ‖deriv g t‖) := by
  have hdiff : ∀ t : ℝ, HasDerivAt g (deriv g t) t := fun t =>
    (hg.differentiable (by decide) t).hasDerivAt
  have hcont_g : Continuous g := hg.continuous
  have hcont_d : Continuous (deriv g) := hg.continuous_deriv (by decide)
  have hcont_nd : Continuous (fun t => ‖deriv g t‖) := continuous_norm.comp hcont_d
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, ‖g y‖ ≤ ‖g x‖ + ∫ t in (0 : ℝ)..1, ‖deriv g t‖ := by
    intro x hx
    have hftc : ∫ t in x..y, deriv g t = g y - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdiff t)
        (hcont_d.intervalIntegrable x y)
    have hnorm_sub : ‖g y - g x‖ ≤ |∫ t in x..y, ‖deriv g t‖| := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_abs_integral_norm
    have habs_le : |∫ t in x..y, ‖deriv g t‖| ≤ ∫ t in (0 : ℝ)..1, ‖deriv g t‖ := by
      rcases le_total x y with hxy | hyx
      · have hnn : 0 ≤ ∫ t in x..y, ‖deriv g t‖ :=
          intervalIntegral.integral_nonneg hxy (fun t _ => norm_nonneg _)
        rw [abs_of_nonneg hnn]
        exact intervalIntegral.integral_mono_interval hx.1 hxy hy.2
          (Filter.Eventually.of_forall (fun t => norm_nonneg _))
          (hcont_nd.intervalIntegrable 0 1)
      · rw [intervalIntegral.integral_symm y x, abs_neg]
        have hnn : 0 ≤ ∫ t in y..x, ‖deriv g t‖ :=
          intervalIntegral.integral_nonneg hyx (fun t _ => norm_nonneg _)
        rw [abs_of_nonneg hnn]
        exact intervalIntegral.integral_mono_interval hy.1 hyx hx.2
          (Filter.Eventually.of_forall (fun t => norm_nonneg _))
          (hcont_nd.intervalIntegrable 0 1)
    have htri : ‖g y‖ ≤ ‖g x‖ + ‖g y - g x‖ := by
      have := norm_add_le (g x) (g y - g x)
      simpa using this
    linarith
  have hint_const : ∫ _x in (0 : ℝ)..1, ‖g y‖ = ‖g y‖ := by
    simp [intervalIntegral.integral_const]
  have hcont_ng : Continuous (fun x => ‖g x‖) := continuous_norm.comp hcont_g
  have hint_rhs : ∫ x in (0 : ℝ)..1, (‖g x‖ + ∫ t in (0 : ℝ)..1, ‖deriv g t‖) =
      (∫ x in (0 : ℝ)..1, ‖g x‖) + (∫ t in (0 : ℝ)..1, ‖deriv g t‖) := by
    rw [intervalIntegral.integral_add (hcont_ng.intervalIntegrable 0 1)
        intervalIntegrable_const]
    simp [intervalIntegral.integral_const]
  rw [← hint_const, ← hint_rhs]
  exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    ((hcont_ng.add continuous_const).intervalIntegrable 0 1) hpt

private lemma norm_le_coord_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ³ → E} (hF : ContDiff ℝ 1 F) (p : ℝ³) (i : Fin 3) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (γ : ℝ → ℝ³) (hγ : ∀ t, γ t = p + (t - y) • EuclideanSpace.single i (1 : ℝ)) :
    ‖F (γ y)‖ ≤ (∫ t in (0 : ℝ)..1, ‖F (γ t)‖) + (∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (γ t)‖) := by
  have hγ_smooth : ContDiff ℝ 1 γ := by
    have heq : γ = fun t => p + (t - y) • EuclideanSpace.single i (1 : ℝ) := funext hγ
    rw [heq]
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hcomp : ContDiff ℝ 1 (F ∘ γ) := hF.comp hγ_smooth
  have hbase := norm_le_intervalIntegral_add_deriv hcomp hy
  have hderiv_le : ∀ t : ℝ, ‖deriv (F ∘ γ) t‖ ≤ ‖fderiv ℝ F (γ t)‖ := by
    intro t
    have hγ_deriv : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) t := by
      have heq : γ = fun s => p + (s - y) • EuclideanSpace.single i (1 : ℝ) := funext hγ
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => s - y) 1 t := (hasDerivAt_id t).sub_const y
      have h2 := h1.smul_const (EuclideanSpace.single i (1 : ℝ))
      simpa using h2.const_add p
    have hF_deriv : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
      (hF.differentiable (by decide) (γ t)).hasFDerivAt
    have hcd : HasDerivAt (F ∘ γ) ((fderiv ℝ F (γ t)) (EuclideanSpace.single i (1 : ℝ))) t :=
      hF_deriv.comp_hasDerivAt t hγ_deriv
    rw [hcd.deriv]
    have hne1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      have h := PiLp.norm_single (p := 2) (β := fun _ : Fin 3 => ℝ) i (1 : ℝ)
      simpa [EuclideanSpace.single] using h
    calc ‖(fderiv ℝ F (γ t)) (EuclideanSpace.single i (1 : ℝ))‖
        ≤ ‖fderiv ℝ F (γ t)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ F (γ t)‖ := by rw [hne1, mul_one]
  have hint_mono : (∫ t in (0 : ℝ)..1, ‖deriv (F ∘ γ) t‖) ≤
      (∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (γ t)‖) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_norm.comp (hcomp.continuous_deriv (by decide))).intervalIntegrable 0 1)
      ((continuous_norm.comp ((hF.continuous_fderiv (by decide)).comp hγ_smooth.continuous)).intervalIntegrable 0 1)
      (fun t _ => hderiv_le t)
  exact hbase.trans (add_le_add le_rfl hint_mono)

private lemma contDiff_nat_of_infty {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (m : ℕ) :
    ContDiff ℝ (m : ℕ) w :=
  hw.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma contDiff_one_iter {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (k : ℕ) :
    ContDiff ℝ 1 (iteratedFDeriv ℝ k w) := by
  have h := (contDiff_nat_of_infty hw (1 + k)).iteratedFDeriv_right (m := (1 : ℕ)) (by norm_cast)
  exact h

private lemma norm_iter_le_coord0 {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (k : ℕ)
    {y0 : ℝ} (hy0 : y0 ∈ Icc (0 : ℝ) 1) (y1 y2 : ℝ) :
    ‖iteratedFDeriv ℝ k w (pt y0 y1 y2)‖ ≤
      (∫ x0 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ k w (pt x0 y1 y2)‖) +
      (∫ x0 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ (k + 1) w (pt x0 y1 y2)‖) := by
  have h := norm_le_coord_integral (contDiff_one_iter hw k) (pt y0 y1 y2) 0 hy0 (fun t => pt t y1 y2)
    (fun t => pt_eq_add_single_0 t y0 y1 y2)
  simpa only [norm_fderiv_iteratedFDeriv] using h

private lemma norm_iter_le_coord1 {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (k : ℕ)
    (x0 : ℝ) {y1 : ℝ} (hy1 : y1 ∈ Icc (0 : ℝ) 1) (y2 : ℝ) :
    ‖iteratedFDeriv ℝ k w (pt x0 y1 y2)‖ ≤
      (∫ x1 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ k w (pt x0 x1 y2)‖) +
      (∫ x1 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ (k + 1) w (pt x0 x1 y2)‖) := by
  have h := norm_le_coord_integral (contDiff_one_iter hw k) (pt x0 y1 y2) 1 hy1 (fun t => pt x0 t y2)
    (fun t => pt_eq_add_single_1 x0 t y1 y2)
  simpa only [norm_fderiv_iteratedFDeriv] using h

private lemma norm_iter_le_coord2 {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (k : ℕ)
    (x0 x1 : ℝ) {y2 : ℝ} (hy2 : y2 ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ k w (pt x0 x1 y2)‖ ≤
      (∫ x2 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ k w (pt x0 x1 x2)‖) +
      (∫ x2 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ (k + 1) w (pt x0 x1 x2)‖) := by
  have h := norm_le_coord_integral (contDiff_one_iter hw k) (pt x0 x1 y2) 2 hy2 (fun t => pt x0 x1 t)
    (fun t => pt_eq_add_single_2 x0 x1 t y2)
  simpa only [norm_fderiv_iteratedFDeriv] using h

private lemma cont_iter_norm {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (k : ℕ) :
    Continuous (fun x : ℝ³ => ‖iteratedFDeriv ℝ k w x‖) :=
  continuous_norm.comp ((contDiff_nat_of_infty hw k).continuous_iteratedFDeriv (n := k) le_rfl)

private lemma cont_i2 {g : ℝ³ → ℝ} (hg : Continuous g) :
    Continuous (fun q : ℝ × ℝ => ∫ x2 in (0 : ℝ)..1, g (pt q.1 q.2 x2)) := by
  have hc : Continuous (Function.uncurry (fun (q : ℝ × ℝ) (x2 : ℝ) => g (pt q.1 q.2 x2))) := by
    have hassoc : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1, (p.1.2, p.2))) :=
      (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (hg.comp continuous_pt).comp hassoc
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

private lemma cont_i12 {g : ℝ³ → ℝ} (hg : Continuous g) :
    Continuous (fun x0 : ℝ => ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, g (pt x0 x1 x2)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cont_i2 hg) 0 1

private lemma sobolev_W31_iterated_aux (N : ℕ → ℝ³ → ℝ)
    (hN_cont : ∀ k, Continuous (N k))
    (h0 : ∀ k y1 y2, ∀ {y0}, y0 ∈ Icc (0 : ℝ) 1 →
      N k (pt y0 y1 y2) ≤ (∫ x0 in (0 : ℝ)..1, N k (pt x0 y1 y2)) + (∫ x0 in (0 : ℝ)..1, N (k + 1) (pt x0 y1 y2)))
    (h1 : ∀ k x0 y2, ∀ {y1}, y1 ∈ Icc (0 : ℝ) 1 →
      N k (pt x0 y1 y2) ≤ (∫ x1 in (0 : ℝ)..1, N k (pt x0 x1 y2)) + (∫ x1 in (0 : ℝ)..1, N (k + 1) (pt x0 x1 y2)))
    (h2 : ∀ k x0 x1, ∀ {y2}, y2 ∈ Icc (0 : ℝ) 1 →
      N k (pt x0 x1 y2) ≤ (∫ x2 in (0 : ℝ)..1, N k (pt x0 x1 x2)) + (∫ x2 in (0 : ℝ)..1, N (k + 1) (pt x0 x1 x2)))
    {y : ℝ³} (hy : y ∈ unitCube) :
    N 0 y ≤
      (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 0 (pt x0 x1 x2)) +
      3 * (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 1 (pt x0 x1 x2)) +
      3 * (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 2 (pt x0 x1 x2)) +
      (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 3 (pt x0 x1 x2)) := by
  have hN_cont_pt : ∀ k, Continuous (fun p : ℝ × (ℝ × ℝ) => N k (pt p.1 p.2.1 p.2.2)) :=
    fun k => (hN_cont k).comp continuous_pt
  have hN_int1_i2 : ∀ k x0, IntervalIntegrable (fun x1 => ∫ x2 in (0 : ℝ)..1, N k (pt x0 x1 x2)) volume 0 1 :=
    fun k x0 => ((cont_i2 (hN_cont k)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hN_int0_i12 : ∀ k, IntervalIntegrable
      (fun x0 => ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N k (pt x0 x1 x2)) volume 0 1 :=
    fun k => (cont_i12 (hN_cont k)).intervalIntegrable 0 1
  have hstep1 : ∀ k x0, N k (pt x0 (y 1) (y 2)) ≤
      (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N k (pt x0 x1 x2)) +
      2 * (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N (k + 1) (pt x0 x1 x2)) +
      (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N (k + 2) (pt x0 x1 x2)) := by
    intro k x0
    have h0' := h1 k x0 (y 2) (hy 1)
    have hA : (∫ x1 in (0 : ℝ)..1, N k (pt x0 x1 (y 2))) ≤
        (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N k (pt x0 x1 x2)) +
        (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N (k + 1) (pt x0 x1 x2)) := by
      rw [← intervalIntegral.integral_add (hN_int1_i2 k x0) (hN_int1_i2 (k + 1) x0)]
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hN_cont_pt k).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1)
        ((hN_int1_i2 k x0).add (hN_int1_i2 (k + 1) x0)) (fun x1 _ => h2 k x0 x1 (hy 2))
    have hB : (∫ x1 in (0 : ℝ)..1, N (k + 1) (pt x0 x1 (y 2))) ≤
        (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N (k + 1) (pt x0 x1 x2)) +
        (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N (k + 2) (pt x0 x1 x2)) := by
      rw [← intervalIntegral.integral_add (hN_int1_i2 (k + 1) x0) (hN_int1_i2 (k + 2) x0)]
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hN_cont_pt (k + 1)).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1)
        ((hN_int1_i2 (k + 1) x0).add (hN_int1_i2 (k + 2) x0)) (fun x1 _ => h2 (k + 1) x0 x1 (hy 2))
    linarith
  have hy_eq : pt (y 0) (y 1) (y 2) = y := by
    ext i; fin_cases i <;> rfl
  have h00 : N 0 y ≤ (∫ x0 in (0 : ℝ)..1, N 0 (pt x0 (y 1) (y 2))) +
      (∫ x0 in (0 : ℝ)..1, N 1 (pt x0 (y 1) (y 2))) := by
    have h := h0 0 (y 1) (y 2) (hy 0)
    rwa [hy_eq] at h
  have hA0 : (∫ x0 in (0 : ℝ)..1, N 0 (pt x0 (y 1) (y 2))) ≤
      (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 0 (pt x0 x1 x2)) +
      2 * (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 1 (pt x0 x1 x2)) +
      (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 2 (pt x0 x1 x2)) := by
    have hr1 : IntervalIntegrable (fun x0 => 2 * ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 1 (pt x0 x1 x2)) volume 0 1 :=
      (hN_int0_i12 1).const_mul 2
    have hr01 : IntervalIntegrable (fun x0 => (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 0 (pt x0 x1 x2)) +
        2 * ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 1 (pt x0 x1 x2)) volume 0 1 :=
      (hN_int0_i12 0).add hr1
    rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hN_int0_i12 0) hr1,
        ← intervalIntegral.integral_add hr01 (hN_int0_i12 2)]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hN_cont_pt 0).comp (continuous_id.prodMk (continuous_const (y := (y 1, y 2))))).intervalIntegrable 0 1)
      (hr01.add (hN_int0_i12 2))
      (fun x0 _ => hstep1 0 x0)
  have hB0 : (∫ x0 in (0 : ℝ)..1, N 1 (pt x0 (y 1) (y 2))) ≤
      (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 1 (pt x0 x1 x2)) +
      2 * (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 2 (pt x0 x1 x2)) +
      (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 3 (pt x0 x1 x2)) := by
    have hr2 : IntervalIntegrable (fun x0 => 2 * ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 2 (pt x0 x1 x2)) volume 0 1 :=
      (hN_int0_i12 2).const_mul 2
    have hr12 : IntervalIntegrable (fun x0 => (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 1 (pt x0 x1 x2)) +
        2 * ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, N 2 (pt x0 x1 x2)) volume 0 1 :=
      (hN_int0_i12 1).add hr2
    rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hN_int0_i12 1) hr2,
        ← intervalIntegral.integral_add hr12 (hN_int0_i12 3)]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hN_cont_pt 1).comp (continuous_id.prodMk (continuous_const (y := (y 1, y 2))))).intervalIntegrable 0 1)
      (hr12.add (hN_int0_i12 3))
      (fun x0 _ => hstep1 1 x0)
  linarith

private lemma sobolev_W31_iterated {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    {y : ℝ³} (hy : y ∈ unitCube) :
    ‖w y‖ ≤
      (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ 0 w (pt x0 x1 x2)‖) +
      3 * (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ 1 w (pt x0 x1 x2)‖) +
      3 * (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ 2 w (pt x0 x1 x2)‖) +
      (∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, ‖iteratedFDeriv ℝ 3 w (pt x0 x1 x2)‖) := by
  have h := sobolev_W31_iterated_aux (fun k x => ‖iteratedFDeriv ℝ k w x‖)
    (fun k => cont_iter_norm hw k)
    (fun k y1 y2 {y0} hy0 => norm_iter_le_coord0 hw k hy0 y1 y2)
    (fun k x0 y2 {y1} hy1 => norm_iter_le_coord1 hw k x0 hy1 y2)
    (fun k x0 x1 {y2} hy2 => norm_iter_le_coord2 hw k x0 x1 hy2)
    hy
  simpa only [norm_iteratedFDeriv_zero] using h

-- Measure-preserving equivalence between ℝ × (ℝ × ℝ) and ℝ³ mapping [0,1]×([0,1]×[0,1]) to unitCube
private def cubeEquiv : ℝ³ ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma volume_preserving_cubeEquiv :
    MeasurePreserving cubeEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow) volume volume :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

private lemma cubeEquiv_symm_apply (p : ℝ × (ℝ × ℝ)) :
    cubeEquiv.symm p = pt p.1 p.2.1 p.2.2 := by
  ext i
  fin_cases i <;> rfl

private lemma cubeEquiv_preimage :
    cubeEquiv ⁻¹' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) = unitCube := by
  ext z
  simp only [mem_preimage, mem_prod, unitCube, mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro hz
    exact ⟨hz 0, hz 1, hz 2⟩

private lemma volume_unitCube : volume unitCube = 1 := by
  rw [← cubeEquiv_preimage, volume_preserving_cubeEquiv.measure_preimage
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      Real.volume_Icc]
  norm_num

private lemma setIntegral_unitCube_eq_iterated {G : ℝ³ → ℝ} (hG : Continuous G) :
    ∫ x in unitCube, G x =
      ∫ x0 in (0 : ℝ)..1, ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, G (pt x0 x1 x2) := by
  let S : Set (ℝ × (ℝ × ℝ)) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hmp := volume_preserving_cubeEquiv.symm cubeEquiv
  have h1 : ∫ x in unitCube, G x = ∫ p in S, G (pt p.1 p.2.1 p.2.2) := by
    have hpre : cubeEquiv.symm ⁻¹' unitCube = S := by
      ext ⟨x0, x1, x2⟩
      simp only [mem_preimage, unitCube, mem_setOf_eq, cubeEquiv_symm_apply, S, mem_prod]
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    have hemb : MeasurableEmbedding cubeEquiv.symm := cubeEquiv.symm.measurableEmbedding
    have h := hmp.setIntegral_preimage_emb hemb G unitCube
    rw [hpre] at h
    rw [← h]
    refine setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
      (fun p _ => by rw [cubeEquiv_symm_apply])
  rw [h1]
  have hGpt : Continuous (fun p : ℝ × (ℝ × ℝ) => G (pt p.1 p.2.1 p.2.2)) :=
    hG.comp continuous_pt
  have hcomp_S : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hint_S : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => G (pt p.1 p.2.1 p.2.2)) S volume :=
    hGpt.continuousOn.integrableOn_compact hcomp_S
  dsimp only [S] at hint_S ⊢
  rw [Measure.volume_eq_prod] at hint_S ⊢
  rw [MeasureTheory.setIntegral_prod _ hint_S]
  have hIoc_eq : ∀ f : ℝ → ℝ, (∫ t in (0 : ℝ)..1, f t) = ∫ t in Icc (0 : ℝ) 1, f t := fun f => by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc
  have h_in1 : ∀ x0 ∈ Icc (0 : ℝ) 1,
      (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G (pt x0 q.1 q.2)) =
      ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, G (pt x0 x1 x2) := by
    intro x0 _
    have hcont2 : Continuous (fun q : ℝ × ℝ => G (pt x0 q.1 q.2)) :=
      hGpt.comp (continuous_const.prodMk continuous_id)
    have hint2 : IntegrableOn (fun q : ℝ × ℝ => G (pt x0 q.1 q.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume :=
      hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod] at hint2 ⊢
    rw [MeasureTheory.setIntegral_prod _ hint2, hIoc_eq]
    refine setIntegral_congr_fun measurableSet_Icc (fun x1 _ => (hIoc_eq _).symm)
  rw [hIoc_eq]
  exact setIntegral_congr_fun measurableSet_Icc h_in1

private lemma isCompact_unitCube : IsCompact unitCube := by
  have hcont : Continuous cubeEquiv := by
    have : (cubeEquiv : ℝ³ → ℝ × (ℝ × ℝ)) = fun z => (z 0, (z 1, z 2)) := by
      ext z <;> rfl
    rw [this]
    exact (EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.prodMk
        (EuclideanSpace.proj (2 : Fin 3)).continuous)
  have hclosed : IsClosed unitCube := by
    rw [← cubeEquiv_preimage]
    exact (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).preimage hcont
  have hbdd : Bornology.IsBounded unitCube := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ 3 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin 3, ‖z i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hi := hz i
        rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
        nlinarith [hi.1, hi.2]
      simpa using hsum
    nlinarith [norm_nonneg z]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma sq_integral_le_integral_sq_unitCube {f : ℝ³ → ℝ} (hf : Continuous f) :
    (∫ x in unitCube, f x) ^ 2 ≤ ∫ x in unitCube, (f x) ^ 2 := by
  have hcomp : IsCompact unitCube := isCompact_unitCube
  have hint_f : IntegrableOn f unitCube volume := hf.continuousOn.integrableOn_compact hcomp
  have hint_f2 : IntegrableOn (fun x => (f x) ^ 2) unitCube volume :=
    (hf.pow 2).continuousOn.integrableOn_compact hcomp
  have hint_1 : IntegrableOn (fun _ : ℝ³ => (1 : ℝ)) unitCube volume :=
    continuous_const.continuousOn.integrableOn_compact hcomp
  let m : ℝ := ∫ x in unitCube, f x
  have hnn : 0 ≤ ∫ x in unitCube, (f x - m) ^ 2 :=
    setIntegral_nonneg (by
      rw [← cubeEquiv_preimage]
      exact cubeEquiv.measurable (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)))
      (fun x _ => sq_nonneg _)
  have hexp : ∫ x in unitCube, (f x - m) ^ 2 =
      (∫ x in unitCube, (f x) ^ 2) - 2 * m * (∫ x in unitCube, f x) +
      m ^ 2 * (∫ _x in unitCube, (1 : ℝ)) := by
    have hpt : (fun x : ℝ³ => (f x - m) ^ 2) =
        fun x => ((f x) ^ 2 - (2 * m) * f x) + m ^ 2 * (1 : ℝ) := by
      ext x; ring
    have hsub_int : IntegrableOn (fun x => (f x) ^ 2 - (2 * m) * f x) unitCube volume :=
      hint_f2.sub (hint_f.const_mul (2 * m))
    have hmul_int : IntegrableOn (fun _ : ℝ³ => m ^ 2 * (1 : ℝ)) unitCube volume :=
      hint_1.const_mul (m ^ 2)
    rw [hpt, integral_add hsub_int hmul_int, integral_sub hint_f2 (hint_f.const_mul (2 * m)),
        integral_const_mul, integral_const_mul]
  have hone : (∫ _x in unitCube, (1 : ℝ)) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitCube]
    simp
  rw [hexp, hone] at hnn
  nlinarith

private lemma sobolev_H3_unitCube {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    {y : ℝ³} (hy : y ∈ unitCube) :
    ‖w y‖ ^ 2 ≤ 20 * ∫ x in unitCube,
      (‖w x‖ ^ 2 + ‖fderiv ℝ w x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 + ‖iteratedFDeriv ℝ 3 w x‖ ^ 2) := by
  have hcomp : IsCompact unitCube := isCompact_unitCube
  let N : ℕ → ℝ³ → ℝ := fun k x => ‖iteratedFDeriv ℝ k w x‖
  have hNi : ∀ k, IntegrableOn (N k) unitCube volume := fun k =>
    (cont_iter_norm hw k).continuousOn.integrableOn_compact hcomp
  let G : ℝ³ → ℝ := fun x =>
    N 0 x + 3 * N 1 x + 3 * N 2 x + N 3 x
  have hG_cont : Continuous G := by
    refine (((cont_iter_norm hw 0).add (continuous_const.mul (cont_iter_norm hw 1))).add
      (continuous_const.mul (cont_iter_norm hw 2))).add (cont_iter_norm hw 3)
  have hW31 : ‖w y‖ ≤ ∫ x in unitCube, G x := by
    have hiter := sobolev_W31_iterated hw hy
    rw [← setIntegral_unitCube_eq_iterated (cont_iter_norm hw 0),
        ← setIntegral_unitCube_eq_iterated (cont_iter_norm hw 1),
        ← setIntegral_unitCube_eq_iterated (cont_iter_norm hw 2),
        ← setIntegral_unitCube_eq_iterated (cont_iter_norm hw 3)] at hiter
    have hcomb : ∫ x in unitCube, G x =
        (∫ x in unitCube, N 0 x) + 3 * (∫ x in unitCube, N 1 x) +
        3 * (∫ x in unitCube, N 2 x) + (∫ x in unitCube, N 3 x) := by
      have i1 : IntegrableOn (fun x => 3 * N 1 x) unitCube volume := (hNi 1).const_mul 3
      have i2 : IntegrableOn (fun x => 3 * N 2 x) unitCube volume := (hNi 2).const_mul 3
      have i01 : IntegrableOn (fun x => N 0 x + 3 * N 1 x) unitCube volume := (hNi 0).add i1
      have i012 : IntegrableOn (fun x => N 0 x + 3 * N 1 x + 3 * N 2 x) unitCube volume := i01.add i2
      dsimp only [G]
      rw [integral_add i012 (hNi 3), integral_add i01 i2, integral_add (hNi 0) i1,
          integral_const_mul, integral_const_mul]
    linarith
  have hsq1 : ‖w y‖ ^ 2 ≤ (∫ x in unitCube, G x) ^ 2 := by
    nlinarith [norm_nonneg (w y)]
  have hsq2 : (∫ x in unitCube, G x) ^ 2 ≤ ∫ x in unitCube, (G x) ^ 2 :=
    sq_integral_le_integral_sq_unitCube hG_cont
  let H : ℝ³ → ℝ := fun x =>
    ‖w x‖ ^ 2 + ‖fderiv ℝ w x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 + ‖iteratedFDeriv ℝ 3 w x‖ ^ 2
  have hH_cont : Continuous H := by
    refine ((((continuous_norm.comp hw.continuous).pow 2).add
      ((continuous_norm.comp (hw.continuous_fderiv (by simp))).pow 2)).add
      ((cont_iter_norm hw 2).pow 2)).add ((cont_iter_norm hw 3).pow 2)
  have hpt_le : ∀ x : ℝ³, (G x) ^ 2 ≤ 20 * H x := by
    intro x
    dsimp only [G, H, N]
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]
    set a := ‖w x‖
    set b := ‖fderiv ℝ w x‖
    set c := ‖iteratedFDeriv ℝ 2 w x‖
    set d := ‖iteratedFDeriv ℝ 3 w x‖
    nlinarith [sq_nonneg (3 * a - b), sq_nonneg (3 * a - c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b - 3 * d), sq_nonneg (c - 3 * d)]
  have hint_le : (∫ x in unitCube, (G x) ^ 2) ≤ 20 * ∫ x in unitCube, H x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hG_cont.pow 2).continuousOn.integrableOn_compact hcomp)
      ((continuous_const.mul hH_cont).continuousOn.integrableOn_compact hcomp)
      (by
        rw [← cubeEquiv_preimage]
        exact cubeEquiv.measurable (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)))
      (fun x _ => hpt_le x)
  exact (hsq1.trans hsq2).trans hint_le

private lemma integral_norm_sq_le_of_eLpNorm_le {E : Type*} [NormedAddCommGroup E]
    {g : ℝ³ → E} (hg : Continuous g) {C : ℝ}
    (he : eLpNorm g 2 volume ≤ ENNReal.ofReal C) :
    Integrable (fun x => ‖g x‖ ^ 2) volume ∧ ∫ x : ℝ³, ‖g x‖ ^ 2 ≤ (max C 0) ^ 2 := by
  have hmem : MemLp g 2 volume :=
    ⟨hg.aestronglyMeasurable, lt_of_le_of_lt he ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun x => ‖g x‖ ^ 2) volume := hmem.norm.integrable_sq
  have hnn : 0 ≤ max C 0 := le_max_right C 0
  have he' : eLpNorm g 2 volume ≤ ENNReal.ofReal (max C 0) :=
    he.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
  have h2_ne0 : (2 : ENNReal) ≠ 0 := by norm_num
  have h2_neTop : (2 : ENNReal) ≠ ⊤ := by norm_num
  have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne0 h2_neTop (f := g) (μ := volume)
  have h2real : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2real] at heq
  have hlint_le : ∫⁻ x : ℝ³, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((max C 0) ^ 2) := by
    have hpow : (∫⁻ x : ℝ³, ‖g x‖ₑ ^ (2 : ℝ)) = (eLpNorm g 2 volume) ^ (2 : ℝ) := by
      rw [heq, ← ENNReal.rpow_mul]
      norm_num
    rw [hpow]
    calc (eLpNorm g 2 volume) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (max C 0)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow he' (by norm_num)
      _ = ENNReal.ofReal ((max C 0) ^ (2 : ℝ)) := ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)
      _ = ENNReal.ofReal ((max C 0) ^ 2) := by rw [Real.rpow_two]
  have hpt : ∀ x : ℝ³, ENNReal.ofReal (‖g x‖ ^ 2) = ‖g x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ofReal_norm]
  have hof : ENNReal.ofReal (∫ x : ℝ³, ‖g x‖ ^ 2) ≤ ENNReal.ofReal ((max C 0) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun x => sq_nonneg _))]
    simpa only [hpt] using hlint_le
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hof⟩

private lemma setIntegral_unitCube_shift_le {E : Type*} [NormedAddCommGroup E]
    {g : ℝ³ → E} (hgi : Integrable (fun z => ‖g z‖ ^ 2) volume) (x : ℝ³) :
    ∫ y in unitCube, ‖g (x + y)‖ ^ 2 ≤ ∫ z : ℝ³, ‖g z‖ ^ 2 := by
  have hshift_int : Integrable (fun y : ℝ³ => ‖g (x + y)‖ ^ 2) volume := hgi.comp_add_left x
  calc ∫ y in unitCube, ‖g (x + y)‖ ^ 2
      ≤ ∫ y : ℝ³, ‖g (x + y)‖ ^ 2 :=
        setIntegral_le_integral hshift_int (ae_of_all _ (fun y => sq_nonneg _))
    _ = ∫ z : ℝ³, ‖g z‖ ^ 2 := integral_add_left_eq_self (fun z => ‖g z‖ ^ 2) x

/-- Global 3D Sobolev embedding `H³(ℝ³) ↪ L∞(ℝ³)`: for any smooth `w : ℝ³ → ℝ³` with `L²(ℝ³)`
bounds on `w, Dw, D²w, D³w`, `‖w x‖² ≤ 20 * ((max C₀ 0)² + (max C₁ 0)² + (max C₂ 0)² + (max C₃ 0)²)`
uniformly for all `x ∈ ℝ³`. -/
private theorem sobolev_H3_R3 {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    {C₀ C₁ C₂ C₃ : ℝ}
    (h0 : eLpNorm w 2 volume ≤ ENNReal.ofReal C₀)
    (h1 : eLpNorm (iteratedFDeriv ℝ 1 w) 2 volume ≤ ENNReal.ofReal C₁)
    (h2 : eLpNorm (iteratedFDeriv ℝ 2 w) 2 volume ≤ ENNReal.ofReal C₂)
    (h3 : eLpNorm (iteratedFDeriv ℝ 3 w) 2 volume ≤ ENNReal.ofReal C₃)
    (x : ℝ³) :
    ‖w x‖ ^ 2 ≤ 20 * ((max C₀ 0) ^ 2 + (max C₁ 0) ^ 2 + (max C₂ 0) ^ 2 + (max C₃ 0) ^ 2) := by
  have hc0 : Continuous w := hw.continuous
  have hc1 : Continuous (iteratedFDeriv ℝ 1 w) :=
    hw.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hc2 : Continuous (iteratedFDeriv ℝ 2 w) :=
    hw.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hc3 : Continuous (iteratedFDeriv ℝ 3 w) :=
    hw.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  obtain ⟨hi0, hb0⟩ := integral_norm_sq_le_of_eLpNorm_le hc0 h0
  obtain ⟨hi1, hb1⟩ := integral_norm_sq_le_of_eLpNorm_le hc1 h1
  obtain ⟨hi2, hb2⟩ := integral_norm_sq_le_of_eLpNorm_le hc2 h2
  obtain ⟨hi3, hb3⟩ := integral_norm_sq_le_of_eLpNorm_le hc3 h3
  let wx : ℝ³ → ℝ³ := fun y => w (x + y)
  have hwx : ContDiff ℝ ∞ wx := hw.comp (contDiff_const.add contDiff_id)
  have h0_mem : (0 : ℝ³) ∈ unitCube := fun i => ⟨le_rfl, zero_le_one⟩
  have hcube := sobolev_H3_unitCube hwx h0_mem
  have hwx0 : wx 0 = w x := by simp [wx]
  rw [hwx0] at hcube
  have hcomp : IsCompact unitCube := isCompact_unitCube
  have hiter_eq : ∀ k (y : ℝ³), ‖iteratedFDeriv ℝ k wx y‖ ^ 2 = ‖iteratedFDeriv ℝ k w (x + y)‖ ^ 2 := by
    intro k y
    rw [show wx = fun z => w (x + z) from rfl, iteratedFDeriv_comp_add_left]
  have hfderiv_eq : ∀ y : ℝ³, ‖fderiv ℝ wx y‖ ^ 2 = ‖iteratedFDeriv ℝ 1 w (x + y)‖ ^ 2 := by
    intro y
    rw [← norm_iteratedFDeriv_one, hiter_eq 1 y]
  have hsplit :
      ∫ y in unitCube,
        (‖wx y‖ ^ 2 + ‖fderiv ℝ wx y‖ ^ 2 + ‖iteratedFDeriv ℝ 2 wx y‖ ^ 2 + ‖iteratedFDeriv ℝ 3 wx y‖ ^ 2) =
      (∫ y in unitCube, ‖w (x + y)‖ ^ 2) +
      (∫ y in unitCube, ‖iteratedFDeriv ℝ 1 w (x + y)‖ ^ 2) +
      (∫ y in unitCube, ‖iteratedFDeriv ℝ 2 w (x + y)‖ ^ 2) +
      (∫ y in unitCube, ‖iteratedFDeriv ℝ 3 w (x + y)‖ ^ 2) := by
    have hpt : ∀ y : ℝ³,
        ‖wx y‖ ^ 2 + ‖fderiv ℝ wx y‖ ^ 2 + ‖iteratedFDeriv ℝ 2 wx y‖ ^ 2 + ‖iteratedFDeriv ℝ 3 wx y‖ ^ 2 =
        ‖w (x + y)‖ ^ 2 + ‖iteratedFDeriv ℝ 1 w (x + y)‖ ^ 2 +
          ‖iteratedFDeriv ℝ 2 w (x + y)‖ ^ 2 + ‖iteratedFDeriv ℝ 3 w (x + y)‖ ^ 2 := by
      intro y
      rw [hfderiv_eq y, hiter_eq 2 y, hiter_eq 3 y]
    simp_rw [hpt]
    have i0 : IntegrableOn (fun y => ‖w (x + y)‖ ^ 2) unitCube volume :=
      (hi0.comp_add_left x).integrableOn
    have i1 : IntegrableOn (fun y => ‖iteratedFDeriv ℝ 1 w (x + y)‖ ^ 2) unitCube volume :=
      (hi1.comp_add_left x).integrableOn
    have i2 : IntegrableOn (fun y => ‖iteratedFDeriv ℝ 2 w (x + y)‖ ^ 2) unitCube volume :=
      (hi2.comp_add_left x).integrableOn
    have i3 : IntegrableOn (fun y => ‖iteratedFDeriv ℝ 3 w (x + y)‖ ^ 2) unitCube volume :=
      (hi3.comp_add_left x).integrableOn
    have i01 : IntegrableOn (fun y => ‖w (x + y)‖ ^ 2 + ‖iteratedFDeriv ℝ 1 w (x + y)‖ ^ 2) unitCube volume :=
      i0.add i1
    have i012 : IntegrableOn (fun y => ‖w (x + y)‖ ^ 2 + ‖iteratedFDeriv ℝ 1 w (x + y)‖ ^ 2 +
        ‖iteratedFDeriv ℝ 2 w (x + y)‖ ^ 2) unitCube volume :=
      i01.add i2
    rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1]
  rw [hsplit] at hcube
  have l0 := (setIntegral_unitCube_shift_le hi0 x).trans hb0
  have l1 := (setIntegral_unitCube_shift_le hi1 x).trans hb1
  have l2 := (setIntegral_unitCube_shift_le hi2 x).trans hb2
  have l3 := (setIntegral_unitCube_shift_le hi3 x).trans hb3
  linarith

end Sobolev

section ParabolicScaling

/- ## Parabolic Scaling Invariance of 3D Navier-Stokes on `ℝ³` -/

private lemma iteratedFDeriv_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (c lam : ℝ) (m : ℕ) (x : ℝ³) :
    iteratedFDeriv ℝ m (fun y : ℝ³ => c • f (lam • y)) x =
      (c * lam ^ m) • iteratedFDeriv ℝ m f (lam • x) := by
  let L : ℝ³ →L[ℝ] ℝ³ := lam • ContinuousLinearMap.id ℝ ℝ³
  have hfun : (fun y : ℝ³ => c • f (lam • y)) = c • (f ∘ L) := rfl
  have hcomp_cd : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.contDiff
  have hm_le : (m : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)
  rw [hfun, iteratedFDeriv_const_smul_apply (hcomp_cd.contDiffAt.of_le hm_le),
      L.iteratedFDeriv_comp_right hf x hm_le]
  ext v
  simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    L, ContinuousLinearMap.id_apply]
  have hsmul : iteratedFDeriv ℝ m f (lam • x) (fun i => lam • v i) =
      (∏ _i : Fin m, lam) • iteratedFDeriv ℝ m f (lam • x) v :=
    (iteratedFDeriv ℝ m f (lam • x)).map_smul_univ (fun _ => lam) v
  rw [hsmul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]

private lemma fderiv_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c lam : ℝ) {f : ℝ³ → E} {x : ℝ³} (hf : DifferentiableAt ℝ f (lam • x)) :
    fderiv ℝ (fun y : ℝ³ => c • f (lam • y)) x = (c * lam) • fderiv ℝ f (lam • x) := by
  let L : ℝ³ →L[ℝ] ℝ³ := lam • ContinuousLinearMap.id ℝ ℝ³
  have hL : HasFDerivAt (fun y : ℝ³ => lam • y) L x := L.hasFDerivAt
  have h1 : HasFDerivAt (fun y : ℝ³ => f (lam • y)) ((fderiv ℝ f (lam • x)).comp L) x :=
    hf.hasFDerivAt.comp x hL
  have h2 : HasFDerivAt (fun y : ℝ³ => c • f (lam • y)) (c • ((fderiv ℝ f (lam • x)).comp L)) x :=
    h1.const_smul c
  rw [h2.fderiv]
  ext u
  simp [L, mul_smul]

private lemma divergence_scale (c lam : ℝ) {f : ℝ³ → ℝ³} {x : ℝ³}
    (hf : DifferentiableAt ℝ f (lam • x)) :
    ∇⬝ (fun y : ℝ³ => c • f (lam • y)) x = (c * lam) * ∇⬝ f (lam • x) := by
  simp [divergence, fderiv_scale c lam hf]

private lemma gradient_scale (c lam : ℝ) {q : ℝ³ → ℝ} {x : ℝ³}
    (hq : DifferentiableAt ℝ q (lam • x)) :
    gradient (fun y : ℝ³ => c * q (lam • y)) x = (c * lam) • gradient q (lam • x) := by
  have hfun : (fun y : ℝ³ => c * q (lam • y)) = fun y => c • q (lam • y) := rfl
  rw [hfun]
  apply (InnerProductSpace.toDual ℝ ℝ³).injective
  rw [toDual_gradient, map_smul, toDual_gradient, fderiv_scale c lam hq]

private lemma laplacian_scale {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) (c lam : ℝ) (x : ℝ³) :
    Δ (fun y : ℝ³ => c • f (lam • y)) x = (c * lam ^ 2) • Δ f (lam • x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  dsimp only
  rw [iteratedFDeriv_scale hf c lam 2 x, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rfl

private lemma slice_x_Ico {w : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (w · t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 : ContDiffWithinAt ℝ ∞ (fun z : ℝ³ => (↿w) (z, t)) univ x :=
    (hw (x, t) ⟨mem_univ x, ht⟩).comp x
      (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
      (fun z _ => mk_mem_prod (mem_univ z) ht)
  exact h1.contDiffAt Filter.univ_mem

private lemma slice_p_Ico {q : ℝ³ → ℝ → ℝ} {T : ℝ}
    (hq : ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (q · t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 : ContDiffWithinAt ℝ ∞ (fun z : ℝ³ => (↿q) (z, t)) univ x :=
    (hq (x, t) ⟨mem_univ x, ht⟩).comp x
      (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
      (fun z _ => mk_mem_prod (mem_univ z) ht)
  exact h1.contDiffAt Filter.univ_mem

private lemma derivWithin_time_scale {v : ℝ³ → ℝ → ℝ³} {T lam : ℝ} (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) (x : ℝ³) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    derivWithin (fun τ : ℝ => lam • v (lam • x) (T * τ)) (Ici 0) s =
      (lam * T) • derivWithin (v (lam • x) ·) (Ici 0) (T * s) := by
  have hTs : T * s ∈ Ico (0 : ℝ) T := ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
  have hv_cd : ContDiffWithinAt ℝ ∞ (v (lam • x) ·) (Ico 0 T) (T * s) :=
    (hv (lam • x, T * s) ⟨mem_univ _, hTs⟩).comp (T * s)
      (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
      (fun τ hτ => ⟨mem_univ _, hτ⟩)
  have hdiff_Ico : DifferentiableWithinAt ℝ (v (lam • x) ·) (Ico 0 T) (T * s) :=
    hv_cd.differentiableWithinAt (by simp)
  have hIco_nhds : Ico (0 : ℝ) T ∈ nhdsWithin (T * s) (Ici 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Iio T, isOpen_Iio, hTs.2, fun τ hτ => ⟨hτ.2, hτ.1⟩⟩
  have hdiff_Ici : DifferentiableWithinAt ℝ (v (lam • x) ·) (Ici 0) (T * s) :=
    hdiff_Ico.mono_of_mem_nhdsWithin hIco_nhds
  have hinner : HasDerivWithinAt (fun τ : ℝ => T * τ) T (Ici 0) s := by
    simpa using (hasDerivWithinAt_id s (Ici 0)).const_mul T
  have hmaps : MapsTo (fun τ : ℝ => T * τ) (Ici 0) (Ici 0) := fun τ hτ =>
    mul_nonneg hT.le hτ
  have hcomp : HasDerivWithinAt (fun τ : ℝ => v (lam • x) (T * τ))
      (T • derivWithin (v (lam • x) ·) (Ici 0) (T * s)) (Ici 0) s :=
    hdiff_Ici.hasDerivWithinAt.scomp s hinner hmaps
  have hsmul : HasDerivWithinAt (fun τ : ℝ => lam • v (lam • x) (T * τ))
      (lam • (T • derivWithin (v (lam • x) ·) (Ici 0) (T * s))) (Ici 0) s :=
    hcomp.const_smul lam
  rw [hsmul.derivWithin (uniqueDiffOn_Ici (0 : ℝ) s hs.1), smul_smul]

private lemma initialVelocityConditionDecay_scale {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) {lam : ℝ} (hlam : 0 < lam) :
    InitialVelocityConditionDecay (fun x : ℝ³ => lam • u₀ (lam • x)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [divergence_scale lam lam (hu₀.smooth.differentiable (by simp) (lam • x)),
      hu₀.div_free, mul_zero]
  · exact (hu₀.smooth.comp (contDiff_id.const_smul lam)).const_smul lam
  · intro m K
    obtain ⟨C, hC⟩ := hu₀.decay m K
    have hC_nn : 0 ≤ C := by
      have h0 := hC 0
      simp only [norm_zero, add_zero, Real.one_rpow, div_one] at h0
      exact (norm_nonneg _).trans h0
    set clo : ℝ := min 1 lam
    set chi : ℝ := max 1 lam
    have hclo_pos : 0 < clo := lt_min zero_lt_one hlam
    have hchi_pos : 0 < chi := lt_of_lt_of_le zero_lt_one (le_max_left 1 lam)
    by_cases hK : 0 ≤ K
    · refine ⟨lam ^ (m + 1) * (C / clo ^ K), fun x => ?_⟩
      rw [iteratedFDeriv_scale hu₀.smooth lam lam m x, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hlam (pow_pos hlam m))]
      have hpow_eq : lam * lam ^ m = lam ^ (m + 1) := by ring
      rw [hpow_eq]
      have hbase_le : clo * (1 + ‖x‖) ≤ 1 + ‖lam • x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
        have h1 : clo ≤ 1 := min_le_left 1 lam
        have h2 : clo ≤ lam := min_le_right 1 lam
        nlinarith [norm_nonneg x]
      have h1x_pos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      have hden_le : clo ^ K * (1 + ‖x‖) ^ K ≤ (1 + ‖lam • x‖) ^ K := by
        rw [← Real.mul_rpow hclo_pos.le h1x_pos.le]
        exact Real.rpow_le_rpow (mul_pos hclo_pos h1x_pos).le hbase_le hK
      have hden_pos : 0 < clo ^ K * (1 + ‖x‖) ^ K :=
        mul_pos (Real.rpow_pos_of_pos hclo_pos K) (Real.rpow_pos_of_pos h1x_pos K)
      have hdiv_le : C / (1 + ‖lam • x‖) ^ K ≤ (C / clo ^ K) / (1 + ‖x‖) ^ K := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hC_nn hden_pos hden_le
      calc lam ^ (m + 1) * ‖iteratedFDeriv ℝ m u₀ (lam • x)‖
          ≤ lam ^ (m + 1) * (C / (1 + ‖lam • x‖) ^ K) :=
            mul_le_mul_of_nonneg_left (hC (lam • x)) (pow_nonneg hlam.le _)
        _ ≤ lam ^ (m + 1) * ((C / clo ^ K) / (1 + ‖x‖) ^ K) :=
            mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg hlam.le _)
        _ = lam ^ (m + 1) * (C / clo ^ K) / (1 + ‖x‖) ^ K := by ring
    · push Not at hK
      refine ⟨lam ^ (m + 1) * (C / chi ^ K), fun x => ?_⟩
      rw [iteratedFDeriv_scale hu₀.smooth lam lam m x, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hlam (pow_pos hlam m))]
      have hpow_eq : lam * lam ^ m = lam ^ (m + 1) := by ring
      rw [hpow_eq]
      have hbase_le : 1 + ‖lam • x‖ ≤ chi * (1 + ‖x‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
        have h1 : 1 ≤ chi := le_max_left 1 lam
        have h2 : lam ≤ chi := le_max_right 1 lam
        nlinarith [norm_nonneg x]
      have h1x_pos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      have h1lx_pos : 0 < 1 + ‖lam • x‖ := by linarith [norm_nonneg (lam • x)]
      have hden_le : chi ^ K * (1 + ‖x‖) ^ K ≤ (1 + ‖lam • x‖) ^ K := by
        rw [← Real.mul_rpow hchi_pos.le h1x_pos.le]
        exact Real.rpow_le_rpow_of_nonpos h1lx_pos hbase_le hK.le
      have hden_pos : 0 < chi ^ K * (1 + ‖x‖) ^ K :=
        mul_pos (Real.rpow_pos_of_pos hchi_pos K) (Real.rpow_pos_of_pos h1x_pos K)
      have hdiv_le : C / (1 + ‖lam • x‖) ^ K ≤ (C / chi ^ K) / (1 + ‖x‖) ^ K := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hC_nn hden_pos hden_le
      calc lam ^ (m + 1) * ‖iteratedFDeriv ℝ m u₀ (lam • x)‖
          ≤ lam ^ (m + 1) * (C / (1 + ‖lam • x‖) ^ K) :=
            mul_le_mul_of_nonneg_left (hC (lam • x)) (pow_nonneg hlam.le _)
        _ ≤ lam ^ (m + 1) * ((C / chi ^ K) / (1 + ‖x‖) ^ K) :=
            mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg hlam.le _)
        _ = lam ^ (m + 1) * (C / chi ^ K) / (1 + ‖x‖) ^ K := by ring

private lemma measurePreserving_smul_R3 {lam : ℝ} (hlam : 0 < lam) :
    MeasurePreserving (fun x : ℝ³ => lam • x) volume
      (ENNReal.ofReal (lam⁻¹ ^ 3) • (volume : Measure ℝ³)) := by
  have hmeas : Measurable (fun x : ℝ³ => lam • x) := (continuous_id.const_smul lam).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre : (fun x : ℝ³ => lam • x) ⁻¹' s = lam⁻¹ • s := by
    ext x
    simp only [mem_preimage, Set.mem_smul_set]
    constructor
    · intro hx
      exact ⟨lam • x, hx, by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  rw [hpre, Measure.addHaar_smul, Measure.smul_apply, smul_eq_mul]
  have hfin : Module.finrank ℝ ℝ³ = 3 := by
    simp
  rw [hfin, abs_of_pos (pow_pos (inv_pos.mpr hlam) 3)]

private lemma eLpNorm_comp_smul_R3 {E : Type*} [NormedAddCommGroup E]
    {g : ℝ³ → E} (hg : Continuous g) {lam : ℝ} (hlam : 0 < lam) (p : ENNReal) :
    eLpNorm (fun x : ℝ³ => g (lam • x)) p volume =
      (ENNReal.ofReal (lam⁻¹ ^ 3)) ^ (1 / p).toReal * eLpNorm g p volume := by
  have hmp := measurePreserving_smul_R3 hlam
  have hmeas : AEStronglyMeasurable g (ENNReal.ofReal (lam⁻¹ ^ 3) • (volume : Measure ℝ³)) :=
    hg.aestronglyMeasurable
  have h1 := eLpNorm_comp_measurePreserving hmeas hmp (p := p)
  have hne : ENNReal.ofReal (lam⁻¹ ^ 3) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (inv_pos.mpr hlam) 3
  rw [show (fun x : ℝ³ => g (lam • x)) = g ∘ (fun x : ℝ³ => lam • x) from rfl, h1,
      eLpNorm_smul_measure_of_ne_zero hne, smul_eq_mul]

/-- Exact critical `L³(ℝ³)` scale invariance: `‖x ↦ lam • g (lam • x)‖_{L³} = ‖g‖_{L³}` identically
for every continuous `g : ℝ³ → ℝ³` and every `lam > 0`. -/
private theorem eLpNorm_scale_L3_eq {g : ℝ³ → ℝ³} (hg : Continuous g) {lam : ℝ} (hlam : 0 < lam) :
    eLpNorm (fun x : ℝ³ => lam • g (lam • x)) 3 volume = eLpNorm g 3 volume := by
  have h1 : (fun x : ℝ³ => lam • g (lam • x)) = lam • (fun x : ℝ³ => g (lam • x)) := rfl
  rw [h1, eLpNorm_const_smul, eLpNorm_comp_smul_R3 hg hlam 3, ← mul_assoc]
  have h3real : (1 / (3 : ENNReal)).toReal = (1 : ℝ) / 3 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one]
    norm_num
  rw [h3real, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) 3) (by norm_num)]
  have hcancel : (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 3) = lam⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hlam).le]
    norm_num
  rw [hcancel, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hlam,
      ← ENNReal.ofReal_mul hlam.le, mul_inv_cancel₀ hlam.ne', ENNReal.ofReal_one, one_mul]

/-- Exact `H^m(ℝ³)` rescaling bound under parabolic scaling `x ↦ lam • g (lam • x)`. -/
private lemma eLpNorm_scale_Hm_le {g : ℝ³ → ℝ³} (hg : ContDiff ℝ ∞ g) {lam : ℝ} (hlam : 0 < lam)
    (m : ℕ) {C : ℝ} (hC : eLpNorm (iteratedFDeriv ℝ m g) 2 volume ≤ ENNReal.ofReal C) :
    eLpNorm (iteratedFDeriv ℝ m (fun x : ℝ³ => lam • g (lam • x))) 2 volume ≤
      ENNReal.ofReal (lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2) * max C 0) := by
  have hfun : iteratedFDeriv ℝ m (fun x : ℝ³ => lam • g (lam • x)) =
      (lam ^ (m + 1)) • (fun x : ℝ³ => iteratedFDeriv ℝ m g (lam • x)) := by
    ext x v
    rw [iteratedFDeriv_scale hg lam lam m x]
    have hpow : lam * lam ^ m = lam ^ (m + 1) := by ring
    simp [hpow]
  have hcont_m : Continuous (iteratedFDeriv ℝ m g) :=
    hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
  rw [hfun, eLpNorm_const_smul, eLpNorm_comp_smul_R3 hcont_m hlam 2]
  have h2real : (1 / (2 : ENNReal)).toReal = (1 : ℝ) / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one]
    norm_num
  rw [h2real, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) 3) (by norm_num),
      ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (pow_pos hlam (m + 1)),
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hlam.le _)]
  have hC' : eLpNorm (iteratedFDeriv ℝ m g) 2 volume ≤ ENNReal.ofReal (max C 0) :=
    hC.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
  calc ENNReal.ofReal (lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * eLpNorm (iteratedFDeriv ℝ m g) 2 volume
      ≤ ENNReal.ofReal (lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * ENNReal.ofReal (max C 0) :=
        by gcongr
    _ = ENNReal.ofReal (lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2) * max C 0) :=
        (ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hlam.le _) (Real.rpow_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) 3) _))).symm

/-- Full parabolic scaling normalization: any smooth solution `(v, p)` on `ℝ³ × [0, T)` (`T > 0`)
with rapidly decaying initial data `u₀` and uniform `L³` bound `C` rescales via `lam = √T` to a
smooth solution `(vs, ps)` on the unit horizon `ℝ³ × [0, 1)` with rapidly decaying initial data
`u0s` and the EXACT SAME uniform `L³` bound `C`. -/
private theorem parabolic_rescale_ns_solution {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀)
    {T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hinit : ∀ x, v x 0 = u₀ x)
    (hv_cd : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_cd : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C)
    (hL3 : ∃ C : ℝ, ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) :
    let lam := Real.sqrt T
    let u0s : ℝ³ → ℝ³ := fun x => lam • u₀ (lam • x)
    let vs : ℝ³ → ℝ → ℝ³ := fun x s => lam • v (lam • x) (T * s)
    let ps : ℝ³ → ℝ → ℝ := fun x s => T * p (lam • x) (T * s)
    InitialVelocityConditionDecay u0s ∧
    (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, derivWithin (vs x ·) (Ici 0) s + fderiv ℝ (vs · s) x (vs x s) =
      Δ (vs · s) x - gradient (ps · s) x) ∧
    (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, ∇⬝ (vs · s) x = 0) ∧
    (∀ x, vs x 0 = u0s x) ∧
    ContDiffOn ℝ ∞ (↿vs) (univ ×ˢ Ico (0 : ℝ) 1) ∧
    ContDiffOn ℝ ∞ (↿ps) (univ ×ˢ Ico (0 : ℝ) 1) ∧
    (∀ m : ℕ, ∀ S' < (1 : ℝ), ∃ C : ℝ, ∀ s ∈ Icc 0 S',
      eLpNorm (iteratedFDeriv ℝ m (vs · s)) 2 volume ≤ ENNReal.ofReal C) ∧
    (∃ C : ℝ, ∀ s ∈ Ico (0 : ℝ) 1, eLpNorm (vs · s) 3 volume ≤ ENNReal.ofReal C) := by
  intro lam u0s vs ps
  have hlam : 0 < lam := Real.sqrt_pos.mpr hT
  have hlam2 : lam ^ 2 = T := Real.sq_sqrt hT.le
  have hlam_T : lam * T = lam * lam ^ 2 := by rw [hlam2]
  refine ⟨initialVelocityConditionDecay_scale hu₀ hlam, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x s hs
    have hTs : T * s ∈ Ico (0 : ℝ) T := ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
    have hv_s : ContDiff ℝ ∞ (v · (T * s)) := slice_x_Ico hv_cd hTs
    have hp_s : ContDiff ℝ ∞ (p · (T * s)) := slice_p_Ico hp_cd hTs
    have hdt : derivWithin (vs x ·) (Ici 0) s =
        (lam * T) • derivWithin (v (lam • x) ·) (Ici 0) (T * s) :=
      derivWithin_time_scale hT hv_cd x hs
    have hadv : fderiv ℝ (vs · s) x (vs x s) =
        (lam * T) • fderiv ℝ (v · (T * s)) (lam • x) (v (lam • x) (T * s)) := by
      have hfd := fderiv_scale lam lam (hv_s.differentiable (by simp) (lam • x))
      have hvs_eq : (vs · s) = fun y : ℝ³ => lam • v (lam • y) (T * s) := rfl
      rw [hvs_eq, hfd]
      simp only [smul_apply, vs, map_smul, smul_smul]
      congr 1
      nlinarith [hlam2]
    have hlap : Δ (vs · s) x = (lam * T) • Δ (v · (T * s)) (lam • x) := by
      have hvs_eq : (vs · s) = fun y : ℝ³ => lam • v (lam • y) (T * s) := rfl
      rw [hvs_eq, laplacian_scale hv_s lam lam x, hlam2]
    have hgrad : gradient (ps · s) x = (lam * T) • gradient (p · (T * s)) (lam • x) := by
      have hps_eq : (ps · s) = fun y : ℝ³ => T * p (lam • y) (T * s) := rfl
      rw [hps_eq, gradient_scale T lam (hp_s.differentiable (by simp) (lam • x)), mul_comm]
    rw [hdt, hadv, hlap, hgrad, ← smul_add, ← smul_sub, hpde (lam • x) (T * s) hTs]
  · intro x s hs
    have hTs : T * s ∈ Ico (0 : ℝ) T := ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
    have hv_s : ContDiff ℝ ∞ (v · (T * s)) := slice_x_Ico hv_cd hTs
    have hvs_eq : (vs · s) = fun y : ℝ³ => lam • v (lam • y) (T * s) := rfl
    rw [hvs_eq, divergence_scale lam lam (hv_s.differentiable (by simp) (lam • x)),
      hdiv (lam • x) (T * s) hTs, mul_zero]
  · intro x
    simp [vs, u0s, hinit]
  · have hmap_cd : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => (lam • q.1, T * q.2)) (univ ×ˢ Ico (0 : ℝ) 1) :=
      ((contDiff_fst.const_smul lam).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
    have hmaps : MapsTo (fun q : ℝ³ × ℝ => (lam • q.1, T * q.2)) (univ ×ˢ Ico (0 : ℝ) 1) (univ ×ˢ Ico 0 T) :=
      fun q hq => ⟨mem_univ _, mul_nonneg hT.le hq.2.1, by nlinarith [hq.2.2]⟩
    exact (hv_cd.comp hmap_cd hmaps).const_smul lam
  · have hmap_cd : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => (lam • q.1, T * q.2)) (univ ×ˢ Ico (0 : ℝ) 1) :=
      ((contDiff_fst.const_smul lam).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
    have hmaps : MapsTo (fun q : ℝ³ × ℝ => (lam • q.1, T * q.2)) (univ ×ˢ Ico (0 : ℝ) 1) (univ ×ˢ Ico 0 T) :=
      fun q hq => ⟨mem_univ _, mul_nonneg hT.le hq.2.1, by nlinarith [hq.2.2]⟩
    exact contDiffOn_const.mul (hp_cd.comp hmap_cd hmaps)
  · intro m S' hS'
    obtain ⟨C, hC⟩ := hHm m (T * S') (by nlinarith)
    refine ⟨lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2) * max C 0, fun s hs => ?_⟩
    have hTs_Icc : T * s ∈ Icc 0 (T * S') := ⟨mul_nonneg hT.le hs.1, mul_le_mul_of_nonneg_left hs.2 hT.le⟩
    have hTs_Ico : T * s ∈ Ico 0 T := ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2, hS']⟩
    have hv_s : ContDiff ℝ ∞ (v · (T * s)) := slice_x_Ico hv_cd hTs_Ico
    exact eLpNorm_scale_Hm_le hv_s hlam m (hC (T * s) hTs_Icc)
  · obtain ⟨C, hC⟩ := hL3
    refine ⟨C, fun s hs => ?_⟩
    have hTs : T * s ∈ Ico 0 T := ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
    have hv_s : ContDiff ℝ ∞ (v · (T * s)) := slice_x_Ico hv_cd hTs
    have hvs_eq : (vs · s) = fun y : ℝ³ => lam • v (lam • y) (T * s) := rfl
    rw [hvs_eq, eLpNorm_scale_L3_eq hv_s.continuous hlam]
    exact hC (T * s) hTs

end ParabolicScaling

/-- Unit-horizon (`T = 1`) critical `L³ → H¹` enstrophy bound on `ℝ³`. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico (0 : ℝ) 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) →
      (∃ C₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (v · t) 2 volume ≤ ENNReal.ofReal C₀) ∧
      (∃ C₁ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (iteratedFDeriv ℝ 1 (v · t)) 2 volume ≤ ENNReal.ofReal C₁)

/-- Unit-horizon (`T = 1`) higher-order `H¹ → H³` persistence on `ℝ³`. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico (0 : ℝ) 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ C₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (v · t) 2 volume ≤ ENNReal.ofReal C₀) →
      (∃ C₁ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (iteratedFDeriv ℝ 1 (v · t)) 2 volume ≤ ENNReal.ofReal C₁) →
      (∃ C₂ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (iteratedFDeriv ℝ 2 (v · t)) 2 volume ≤ ENNReal.ofReal C₂) ∧
      (∃ C₃ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (iteratedFDeriv ℝ 3 (v · t)) 2 volume ≤ ENNReal.ofReal C₃)

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u₀ hu₀ T hT _hT1 v p ⟨hpde, hdiv, hinit, hv_cd, hp_cd, hHm⟩ hL3
  have hres := parabolic_rescale_ns_solution hu₀ hT hpde hdiv hinit hv_cd hp_cd hHm hL3
  dsimp only at hres
  obtain ⟨hu0s, hpde_s, hdiv_s, hinit_s, hv_s, hp_s, hHm_s, hL3_s⟩ := hres
  set lam := Real.sqrt T
  have hlam : 0 < lam := Real.sqrt_pos.mpr hT
  let vs : ℝ³ → ℝ → ℝ³ := fun x s => lam • v (lam • x) (T * s)
  obtain ⟨⟨C₀, hC₀⟩, ⟨C₁, hC₁⟩⟩ :=
    h1 _ hu0s vs _ ⟨hpde_s, hdiv_s, hinit_s, hv_s, hp_s, hHm_s⟩ hL3_s
  obtain ⟨⟨C₂, hC₂⟩, ⟨C₃, hC₃⟩⟩ :=
    h2 _ hu0s vs _ ⟨hpde_s, hdiv_s, hinit_s, hv_s, hp_s, hHm_s⟩ ⟨C₀, hC₀⟩ ⟨C₁, hC₁⟩
  set B := Real.sqrt (20 * ((max C₀ 0) ^ 2 + (max C₁ 0) ^ 2 + (max C₂ 0) ^ 2 + (max C₃ 0) ^ 2))
  refine ⟨B / lam, fun y t ht => ?_⟩
  have hs : t / T ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).mpr ht.2⟩
  have hvs_t : ContDiff ℝ ∞ (vs · (t / T)) := slice_x_Ico hv_s hs
  have hsq := sobolev_H3_R3 hvs_t (hC₀ (t / T) hs) (hC₁ (t / T) hs) (hC₂ (t / T) hs)
    (hC₃ (t / T) hs) (lam⁻¹ • y)
  have hnorm_vs : ‖vs (lam⁻¹ • y) (t / T)‖ ≤ B := by
    have hB_nn : 0 ≤ 20 * ((max C₀ 0) ^ 2 + (max C₁ 0) ^ 2 + (max C₂ 0) ^ 2 + (max C₃ 0) ^ 2) := by
      positivity
    calc ‖vs (lam⁻¹ • y) (t / T)‖
        = Real.sqrt (‖vs (lam⁻¹ • y) (t / T)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ B := Real.sqrt_le_sqrt hsq
  have heval : vs (lam⁻¹ • y) (t / T) = lam • v y t := by
    simp only [vs, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, mul_div_cancel₀ _ hT.ne']
  rw [heval, norm_smul, Real.norm_eq_abs, abs_of_pos hlam] at hnorm_vs
  exact (le_div_iff₀' hlam).mpr hnorm_vs

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1
