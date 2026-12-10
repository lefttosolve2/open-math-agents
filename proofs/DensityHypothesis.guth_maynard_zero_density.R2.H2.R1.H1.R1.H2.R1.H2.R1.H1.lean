import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of the Critical-Line Quartic Sobolev Local Majorant

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1` by:
1. Establishing holomorphic `C¹` smoothness of `u ↦ ζ(1/2 + iu)` and continuity of
   `u ↦ deriv riemannZeta (1/2 + iu)` via Cauchy's integral derivative theorem on `{z : ℂ | z ≠ 1}`.
2. Applying the singularity-free squared-curve identity `F(u) = ‖(ζ(1/2 + iu))²‖² = ‖ζ(1/2 + iu)‖⁴`
   together with Young's polynomial inequality `4 a³ b ≤ 3 a⁴ + b⁴` and the fundamental theorem of
   calculus on `[t - 1/2, t + 1/2]`.
-/

open Complex MeasureTheory

private lemma quartic_young_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * a ^ 3 * b ≤ 3 * a ^ 4 + b ^ 4 := by
  have hsq : 0 ≤ (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + b ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith

private lemma quartic_sobolev_unit_interval (g g' : ℝ → ℂ)
    (hg : ∀ u : ℝ, HasDerivAt g (g' u) u) (hg'Cont : Continuous g') (t : ℝ) :
    ‖g t‖ ^ 4 ≤ ∫ u in (t - 1 / 2)..(t + 1 / 2), (4 * ‖g u‖ ^ 4 + ‖g' u‖ ^ 4) := by
  have hgCont : Continuous g := continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt
  let G : ℝ → ℂ := fun u => g u * g u
  let G' : ℝ → ℂ := fun u => 2 * g u * g' u
  have hG : ∀ u : ℝ, HasDerivAt G (G' u) u := by
    intro u
    have h := (hg u).mul (hg u)
    have hEq : g' u * g u + g u * g' u = G' u := by
      change g' u * g u + g u * g' u = 2 * g u * g' u; ring
    rwa [hEq] at h
  let F : ℝ → ℝ := fun u => (G u).re ^ 2 + (G u).im ^ 2
  let F' : ℝ → ℝ := fun u => 2 * (G u).re * (G' u).re + 2 * (G u).im * (G' u).im
  have hFEq : ∀ u : ℝ, F u = ‖g u‖ ^ 4 := by
    intro u
    have h1 : F u = ‖G u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (G u).re ^ 2 + (G u).im ^ 2 = (G u).re * (G u).re + (G u).im * (G u).im
      ring
    have h2 : ‖G u‖ = ‖g u‖ ^ 2 := by change ‖g u * g u‖ = ‖g u‖ ^ 2; rw [norm_mul, sq]
    rw [h1, h2]; ring
  have hFDeriv : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have hre : HasDerivAt (fun x => (G x).re) (G' u).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hG u)
    have him : HasDerivAt (fun x => (G x).im) (G' u).im u :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hG u)
    have hsum := (hre.pow 2).add (him.pow 2)
    have hEq : (2 : ℕ) * (G u).re ^ (2 - 1) * (G' u).re +
        (2 : ℕ) * (G u).im ^ (2 - 1) * (G' u).im = F' u := by
      change (2 : ℝ) * (G u).re ^ 1 * (G' u).re + (2 : ℝ) * (G u).im ^ 1 * (G' u).im =
        2 * (G u).re * (G' u).re + 2 * (G u).im * (G' u).im
      ring
    rwa [hEq] at hsum
  have hF'Cont : Continuous F' := by
    have hGCont : Continuous G := hgCont.mul hgCont
    have hG'Cont : Continuous G' := (continuous_const.mul hgCont).mul hg'Cont
    dsimp [F']
    continuity
  let M_fn : ℝ → ℝ := fun v => 3 * ‖g v‖ ^ 4 + ‖g' v‖ ^ 4
  have hMCont : Continuous M_fn := by dsimp [M_fn]; continuity
  have hF'Bound : ∀ v : ℝ, |F' v| ≤ M_fn v := by
    intro v
    have hCS : |F' v| ≤ 2 * ‖G v‖ * ‖G' v‖ := by
      have hSq : (F' v) ^ 2 ≤ (2 * ‖G v‖ * ‖G' v‖) ^ 2 := by
        have hN1 : ‖G v‖ ^ 2 = (G v).re ^ 2 + (G v).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hN2 : ‖G' v‖ ^ 2 = (G' v).re ^ 2 + (G' v).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hLag : 0 ≤ (2 * ((G v).re * (G' v).im - (G v).im * (G' v).re)) ^ 2 := sq_nonneg _
        dsimp [F']
        nlinarith [hN1, hN2, hLag]
      exact (sq_le_sq.mp hSq).trans_eq (abs_of_nonneg (by positivity))
    have hProd : 2 * ‖G v‖ * ‖G' v‖ = 4 * ‖g v‖ ^ 3 * ‖g' v‖ := by
      have h1 : ‖G v‖ = ‖g v‖ ^ 2 := by change ‖g v * g v‖ = ‖g v‖ ^ 2; rw [norm_mul, sq]
      have h2 : ‖G' v‖ = 2 * ‖g v‖ * ‖g' v‖ := by
        change ‖2 * g v * g' v‖ = 2 * ‖g v‖ * ‖g' v‖
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
      rw [h1, h2]; ring
    exact (hCS.trans_eq hProd).trans
      (quartic_young_bound ‖g v‖ ‖g' v‖ (norm_nonneg _) (norm_nonneg _))
  let C_int : ℝ := ∫ v in (t - 1 / 2)..(t + 1 / 2), M_fn v
  have hPointwise : ∀ u ∈ Set.Icc (t - 1 / 2) (t + 1 / 2), F t ≤ F u + C_int := by
    intro u hu
    simp only [Set.mem_Icc] at hu
    have hFTC : ∫ v in u..t, F' v = F t - F u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hFDeriv x) (hF'Cont.intervalIntegrable _ _)
    have hDiff : F t - F u ≤ |∫ v in u..t, F' v| := (le_abs_self _).trans_eq (by rw [hFTC])
    have hAbsInt : |∫ v in u..t, F' v| ≤ C_int := by
      rcases le_total u t with hut | htu
      · have hSub1 : Set.Ioc u t ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := by
          intro v hv
          simp only [Set.mem_Ioc] at hv ⊢
          exact ⟨by linarith, by linarith⟩
        calc
          |∫ v in u..t, F' v| ≤ ∫ v in u..t, |F' v| :=
            intervalIntegral.abs_integral_le_integral_abs hut
          _ ≤ ∫ v in u..t, M_fn v :=
            intervalIntegral.integral_mono_on hut (hF'Cont.abs.intervalIntegrable _ _)
              (hMCont.intervalIntegrable _ _) (fun x _ => hF'Bound x)
          _ ≤ ∫ v in (t - 1 / 2)..(t + 1 / 2), M_fn v := by
            rw [intervalIntegral.integral_of_le hut,
              intervalIntegral.integral_of_le (by linarith)]
            exact MeasureTheory.setIntegral_mono_set hMCont.integrableOn_Ioc
              (Filter.Eventually.of_forall fun v => by dsimp [M_fn]; positivity)
              (Filter.Eventually.of_forall hSub1)
      · have hSub2 : Set.Ioc t u ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := by
          intro v hv
          simp only [Set.mem_Ioc] at hv ⊢
          exact ⟨by linarith, by linarith⟩
        rw [intervalIntegral.integral_symm t u, abs_neg]
        calc
          |∫ v in t..u, F' v| ≤ ∫ v in t..u, |F' v| :=
            intervalIntegral.abs_integral_le_integral_abs htu
          _ ≤ ∫ v in t..u, M_fn v :=
            intervalIntegral.integral_mono_on htu (hF'Cont.abs.intervalIntegrable _ _)
              (hMCont.intervalIntegrable _ _) (fun x _ => hF'Bound x)
          _ ≤ ∫ v in (t - 1 / 2)..(t + 1 / 2), M_fn v := by
            rw [intervalIntegral.integral_of_le htu,
              intervalIntegral.integral_of_le (by linarith)]
            exact MeasureTheory.setIntegral_mono_set hMCont.integrableOn_Ioc
              (Filter.Eventually.of_forall fun v => by dsimp [M_fn]; positivity)
              (Filter.Eventually.of_forall hSub2)
    linarith
  have hFCont : Continuous F := by dsimp [F]; continuity
  have hAvg := intervalIntegral.integral_mono_on (by linarith : t - 1 / 2 ≤ t + 1 / 2)
    (intervalIntegrable_const (μ := volume))
    ((hFCont.add continuous_const).intervalIntegrable (μ := volume) _ _) hPointwise
  have hConstL : (∫ _u in (t - 1 / 2)..(t + 1 / 2), F t) = F t := by
    rw [intervalIntegral.integral_const]; simp; ring
  have hAddR :
      (∫ u in (t - 1 / 2)..(t + 1 / 2), (F u + C_int)) =
        (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖g u‖ ^ 4) + C_int := by
    rw [intervalIntegral.integral_add (hFCont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp_rw [hFEq]
    simp; ring
  have hG4Cont : Continuous (fun u : ℝ => ‖g u‖ ^ 4) := by continuity
  have hCombine :
      (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖g u‖ ^ 4) + C_int =
        ∫ u in (t - 1 / 2)..(t + 1 / 2), (4 * ‖g u‖ ^ 4 + ‖g' u‖ ^ 4) := by
    dsimp [C_int, M_fn]
    rw [← intervalIntegral.integral_add (hG4Cont.intervalIntegrable (μ := volume) _ _)
      (hMCont.intervalIntegrable (μ := volume) _ _)]
    congr 1; ext u; ring
  rw [← hFEq t, ← hConstL]
  exact hAvg.trans_eq (hAddR.trans hCombine)

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  let γ : ℝ → ℂ := fun u => (1 / 2 : ℂ) + Complex.I * (u : ℂ)
  have hγCont : Continuous γ := by dsimp [γ]; continuity
  have hγNe1 : ∀ u : ℝ, γ u ≠ 1 := by
    intro u heq
    have hre := congr_arg Complex.re heq
    norm_num [γ] at hre
  have hDiffOn : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hDerivDiffOn : DifferentiableOn ℂ (deriv riemannZeta) {z : ℂ | z ≠ 1} :=
    hDiffOn.deriv isOpen_ne
  have hgCont : Continuous (fun u : ℝ => riemannZeta (γ u)) :=
    hDiffOn.continuousOn.comp_continuous hγCont hγNe1
  have hdzCont : Continuous (fun u : ℝ => deriv riemannZeta (γ u)) :=
    hDerivDiffOn.continuousOn.comp_continuous hγCont hγNe1
  let g : ℝ → ℂ := fun u => riemannZeta (γ u)
  let g' : ℝ → ℂ := fun u => deriv riemannZeta (γ u) * Complex.I
  have hg'Cont : Continuous g' := hdzCont.mul continuous_const
  have hgDeriv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
    intro u
    have hγDeriv : HasDerivAt γ Complex.I u := by
      have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hm := hc.const_mul Complex.I
      have ha := (hasDerivAt_const u (1 / 2 : ℂ)).add hm
      have hEq : (0 : ℂ) + Complex.I * 1 = Complex.I := by ring
      rwa [hEq] at ha
    exact ((differentiableAt_riemannZeta (hγNe1 u)).hasDerivAt).comp u hγDeriv
  have hfCont : Continuous (fun u : ℝ =>
      4 * ‖riemannZeta (γ u)‖ ^ 4 + ‖deriv riemannZeta (γ u)‖ ^ 4) := by
    continuity
  refine ⟨hfCont, fun u => by positivity, fun t => ?_⟩
  have hSob := quartic_sobolev_unit_interval g g' hgDeriv hg'Cont t
  have hNormEq : ∀ u : ℝ, ‖g' u‖ = ‖deriv riemannZeta (γ u)‖ := by
    intro u; dsimp [g']; rw [norm_mul, Complex.norm_I, mul_one]
  simpa [g, γ, hNormEq] using hSob
