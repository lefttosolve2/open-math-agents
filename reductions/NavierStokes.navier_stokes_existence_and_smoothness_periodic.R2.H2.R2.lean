import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2
import Mathlib

/-!
# Periodic 3D Sobolev Embedding `H³([0, 1]³) ↪ L∞([0, 1]³)` and `H¹` / `H¹ → H³` Reduction for Navier-Stokes

We reduce `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2` (uniform `L∞`
velocity bound on `ℝ³ × [0, T)`) to two dimensionally sound energy/regularity hypotheses on the
compact fundamental period cube `[0, 1]³`:
1. `H1`: Uniform `H¹([0, 1]³)` enstrophy bound on `[0, T)`.
2. `H2`: Higher-regularity persistence (`H¹([0, 1]³)` bound implies `H³([0, 1]³)` bound on `[0, T)`).

What this file proves unconditionally (zero `sorry`, replacing the dimensionally broken `R2.H2.R1.H1`):
1. **1D Banach-space FTC bound (`norm_le_intervalIntegral_add_deriv`)**:
   For any `C¹` curve `g : ℝ → E` and `y ∈ [0, 1]`,
   `‖g y‖ ≤ (∫ x in (0 : ℝ)..1, ‖g x‖) + (∫ x in (0 : ℝ)..1, ‖deriv g x‖)`.
2. **Exact 3D `W^{3, 1}([0, 1]³) ↪ L∞([0, 1]³)` embedding (`sobolev_W31_unitCube`)**:
   Iterating the Banach-valued coordinate FTC bound across coordinates `0, 1, 2` on
   `iteratedFDeriv ℝ k w` (`k = 0, 1, 2`) and equating the iterated integral with the cube integral
   via the measure-preserving equivalence `ℝ × (ℝ × ℝ) ≃ᵐ ℝ³` yields
   `‖w y‖ ≤ ∫ x in [0, 1]³, (‖w x‖ + 3 ‖Dw x‖ + 3 ‖D²w x‖ + ‖D³w x‖)`.
3. **Homogeneous 3D `H³([0, 1]³) ↪ L∞([0, 1]³)` embedding (`sobolev_H3_unitCube`)**:
   Combining `volume [0, 1]³ = 1`, Jensen/Cauchy-Schwarz `(∫ f)² ≤ ∫ f²`, and the exact 6-square
   identity `(a + 3b + 3c + d)² ≤ 20 (a² + b² + c² + d²)` yields
   `‖w y‖² ≤ 20 * ∫ x in [0, 1]³, (‖w x‖² + ‖Dw x‖² + ‖D²w x‖² + ‖D³w x‖²)`.
4. **1-Periodicity transfer (`exists_unitCube_rep`)**: reduces uniform `L∞(ℝ³)` bounds to `[0, 1]³`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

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

private lemma isOnePeriodic_add_int {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f)
    (x : ℝ³) (i : Fin 3) (n : ℤ) :
    f (x + EuclideanSpace.single i (n : ℝ)) = f x := by
  induction n using Int.induction_on with
  | zero =>
      simp only [Int.cast_zero]
      have h0 : EuclideanSpace.single i (0 : ℝ) = (0 : ℝ³) := by
        ext j; simp [EuclideanSpace.single, PiLp.single_apply]
      rw [h0, add_zero]
  | succ k ih =>
      have hstep : x + EuclideanSpace.single i (((k + 1 : ℤ) : ℝ)) =
          (x + EuclideanSpace.single i ((k : ℤ) : ℝ)) + EuclideanSpace.single i 1 := by
        ext j; simp [EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> ring
      rw [hstep, hf, ih]
  | pred k ih =>
      have hstep : (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) + EuclideanSpace.single i 1 =
          x + EuclideanSpace.single i (((-k : ℤ) : ℝ)) := by
        ext j; simp [EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> ring
      have hper := hf (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) i
      rw [hstep, ih] at hper
      exact hper.symm

private lemma exists_unitCube_rep {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f) (x : ℝ³) :
    ∃ y ∈ unitCube, f x = f y := by
  let y : ℝ³ := pt (Int.fract (x 0)) (Int.fract (x 1)) (Int.fract (x 2))
  have hy_mem : y ∈ unitCube := by
    intro i; fin_cases i
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨y, hy_mem, ?_⟩
  have h0 : x = y + EuclideanSpace.single 0 (⌊x 0⌋ : ℝ) +
      EuclideanSpace.single 1 (⌊x 1⌋ : ℝ) + EuclideanSpace.single 2 (⌊x 2⌋ : ℝ) := by
    ext i
    fin_cases i
    · simp [PiLp.add_apply, y, pt, EuclideanSpace.single, PiLp.single_apply]
    · simp [PiLp.add_apply, y, pt, EuclideanSpace.single, PiLp.single_apply]
    · simp [PiLp.add_apply, y, pt, EuclideanSpace.single, PiLp.single_apply]
  rw [h0, isOnePeriodic_add_int hf _ 2 ⌊x 2⌋,
      isOnePeriodic_add_int hf _ 1 ⌊x 1⌋,
      isOnePeriodic_add_int hf _ 0 ⌊x 0⌋]

private lemma slice_x_Ico {w : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (fun x => w x t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, t)) univ :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

end Sobolev

/-- Uniform `H¹([0, 1]³)` enstrophy bound on `[0, T)` for smooth 1-periodic divergence-free
solutions of the 3D incompressible Navier-Stokes equations (`ν = 1`). -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ E₁ : ℝ, 0 ≤ E₁ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          (‖v x t‖ ^ 2 + ‖fderiv ℝ (v · t) x‖ ^ 2)) ≤ E₁

/-- Higher-regularity persistence (`H¹ → H³`): any smooth 1-periodic divergence-free Navier-Stokes
solution on `[0, T)` with uniformly bounded `H¹([0, 1]³)` energy also has uniformly bounded
`H³([0, 1]³)` energy on `[0, T)`. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (∃ E₁ : ℝ, 0 ≤ E₁ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          (‖v x t‖ ^ 2 + ‖fderiv ℝ (v · t) x‖ ^ 2)) ≤ E₁) →
      ∃ E₃ : ℝ, 0 ≤ E₃ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          (‖v x t‖ ^ 2 + ‖fderiv ℝ (v · t) x‖ ^ 2 +
            ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2 + ‖iteratedFDeriv ℝ 3 (v · t) x‖ ^ 2)) ≤ E₃

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  have hE1 := h1 u₀ hu₀ T hT v p hsol
  obtain ⟨E₃, hE3_nn, hE3⟩ := h2 u₀ hu₀ T hT v p hsol hE1
  refine ⟨Real.sqrt (20 * E₃), fun x t ht => ?_⟩
  obtain ⟨y, hy_cube, hxy⟩ := exists_unitCube_rep (hsol.2.2.2.2.2.1 t ht) x
  have hsmooth : ContDiff ℝ ∞ (fun z => v z t) := slice_x_Ico hsol.2.2.2.1 ht
  have hsob := sobolev_H3_unitCube hsmooth hy_cube
  have hbd : ‖v y t‖ ^ 2 ≤ 20 * E₃ := by
    have hE := hE3 t ht
    linarith
  rw [hxy]
  exact Real.le_sqrt_of_sq_le hbd

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
