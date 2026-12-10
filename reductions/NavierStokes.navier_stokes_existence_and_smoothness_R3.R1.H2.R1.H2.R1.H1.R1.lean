import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1
import Mathlib

/-!
# 3D Gagliardo-Nirenberg-Ladyzhenskaya Inequality (`H¹(ℝ³) ↪ L³(ℝ³)`) and Parabolic Scaling Normalization (`0 < T ≤ 1` to `T = 1`)

We reduce `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1.H1`
(uniform `L³(ℝ³)` velocity bound on `ℝ³ × [0, T)` over all short horizons `0 < T ≤ 1`)
to two unit-horizon (`T = 1` ONLY) energy and enstrophy hypotheses on `ℝ³`:
1. `H1`: Uniform `L²(ℝ³)` kinetic energy bound on `[0, 1)`.
2. `H2`: Uniform `H¹(ℝ³)` enstrophy bound on `[0, 1)`.

What this file proves unconditionally from scratch in Mathlib (zero `sorry`, standard axioms only):
1. **3D Loomis-Whitney inequality in `ENNReal` (`loomis_whitney_3d`)**:
   Three iterated applications of `ENNReal.lintegral_mul_le_Lp_mul_Lq` (Cauchy-Schwarz `p = q = 2`)
   and Tonelli (`lintegral_prod` / `lintegral_prod_symm`) prove
   `∫⁻_{ℝ³} A₀(x₁,x₂)^{1/2} A₁(x₀,x₂)^{1/2} A₂(x₀,x₁)^{1/2} ≤ (∫⁻ A₀)^{1/2} (∫⁻ A₁)^{1/2} (∫⁻ A₂)^{1/2}`.
2. **1D vanishing-at-infinity FTC bound (`ofReal_le_lintegral_deriv_of_lintegral_lt_top`)**:
   Every nonnegative `C¹` function `h : ℝ → ℝ` with finite `L¹(ℝ)` `lintegral` satisfies
   `ENNReal.ofReal (h a) ≤ ∫⁻ s : ℝ, ‖deriv h s‖ₑ` for all `a ∈ ℝ`.
3. **Global 3D Gagliardo-Nirenberg-Ladyzhenskaya inequality (`gagliardo_nirenberg_L3_R3`)**:
   Applying (1) and (2) to `g(x) = ‖w x‖²` with `|∂_i g(x)| ≤ 2 ‖w x‖ ‖Dw x‖` and Cauchy-Schwarz
   yields the exact scale-invariant bound
   `eLpNorm w 3 volume ≤ ENNReal.ofReal (Real.sqrt (2 * max C₀ 0 * max C₁ 0))`
   for every `C¹` field `w : ℝ³ → ℝ³` with `‖w‖_{L²} ≤ C₀` and `‖Dw‖_{L²} ≤ C₁`.
4. **Exact Parabolic Scaling Invariance on `ℝ³` (`parabolic_rescale_ns_solution`, `eLpNorm_scale_L3_eq`)**:
   Normalizes every `T > 0` via `λ = √T` to the unit horizon `T = 1` while preserving
   `InitialVelocityConditionDecay`, the unit-viscosity Navier-Stokes PDE, smoothness, local
   `H^m(ℝ³)` bounds, and the critical `L³(ℝ³)` norm **identically**.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian Pointwise

section GagliardoNirenbergL3

private def pt (x0 x1 x2 : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![x0, x1, x2]

private lemma pt_eq_add_single_0 (x0 y0 x1 x2 : ℝ) :
    pt x0 x1 x2 = pt y0 x1 x2 + (x0 - y0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [pt, EuclideanSpace.single]

private lemma pt_eq_add_single_1 (x0 x1 y1 x2 : ℝ) :
    pt x0 x1 x2 = pt x0 y1 x2 + (x1 - y1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [pt, EuclideanSpace.single]

private lemma pt_eq_add_single_2 (x0 x1 x2 y2 : ℝ) :
    pt x0 x1 x2 = pt x0 x1 y2 + (x2 - y2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [pt, EuclideanSpace.single]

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

private lemma holder_two_two : (2 : ℝ).HolderConjugate 2 := by
  constructor <;> norm_num

private lemma ennnreal_rpow_half_sq (a : ENNReal) : (a ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = a := by
  rw [← ENNReal.rpow_mul]
  norm_num

private lemma lintegral_cs_sqrt {f g : ℝ → ENNReal}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    ∫⁻ t : ℝ, f t ^ ((1 : ℝ) / 2) * g t ^ ((1 : ℝ) / 2) ≤
      (∫⁻ t : ℝ, f t) ^ ((1 : ℝ) / 2) * (∫⁻ t : ℝ, g t) ^ ((1 : ℝ) / 2) := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume holder_two_two
    (hf.pow_const ((1 : ℝ) / 2)) (hg.pow_const ((1 : ℝ) / 2))
  simp only [Pi.mul_apply, ennnreal_rpow_half_sq] at hcs
  exact hcs

/-- 3D Loomis-Whitney inequality in `ENNReal`. -/
private theorem loomis_whitney_3d
    {A0 A1 A2 : ℝ × ℝ → ENNReal}
    (hA0 : Measurable A0) (hA1 : Measurable A1) (hA2 : Measurable A2)
    {F : ℝ × (ℝ × ℝ) → ENNReal} (hF : Measurable F)
    (hle : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(volume.prod (volume.prod volume)),
      F p ≤ A0 (p.2.1, p.2.2) ^ ((1 : ℝ) / 2) *
            A1 (p.1, p.2.2) ^ ((1 : ℝ) / 2) *
            A2 (p.1, p.2.1) ^ ((1 : ℝ) / 2)) :
    ∫⁻ p : ℝ × (ℝ × ℝ), F p ∂(volume.prod (volume.prod volume)) ≤
      (∫⁻ q : ℝ × ℝ, A0 q ∂(volume.prod volume)) ^ ((1 : ℝ) / 2) *
      (∫⁻ q : ℝ × ℝ, A1 q ∂(volume.prod volume)) ^ ((1 : ℝ) / 2) *
      (∫⁻ q : ℝ × ℝ, A2 q ∂(volume.prod volume)) ^ ((1 : ℝ) / 2) := by
  let R : ℝ × (ℝ × ℝ) → ENNReal := fun p =>
    A0 (p.2.1, p.2.2) ^ ((1 : ℝ) / 2) *
    A1 (p.1, p.2.2) ^ ((1 : ℝ) / 2) *
    A2 (p.1, p.2.1) ^ ((1 : ℝ) / 2)
  have hR_meas : Measurable R := by
    refine (((hA0.comp (measurable_snd.fst.prodMk measurable_snd.snd)).pow_const _).mul
      ((hA1.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const _)).mul
      ((hA2.comp (measurable_fst.prodMk measurable_snd.fst)).pow_const _)
  have hstep0 : ∫⁻ p : ℝ × (ℝ × ℝ), F p ∂(volume.prod (volume.prod volume)) ≤
      ∫⁻ p : ℝ × (ℝ × ℝ), R p ∂(volume.prod (volume.prod volume)) :=
    lintegral_mono_ae hle
  -- Rewrite ∫⁻ R as ∫⁻ x2, ∫⁻ x1, ∫⁻ x0, R (x0, x1, x2)
  have hR_split :
      ∫⁻ p : ℝ × (ℝ × ℝ), R p ∂(volume.prod (volume.prod volume)) =
      ∫⁻ x2 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x0 : ℝ, R (x0, x1, x2) := by
    rw [lintegral_prod_symm R hR_meas.aemeasurable]
    have hinner_meas : Measurable (fun q : ℝ × ℝ => ∫⁻ x0 : ℝ, R (x0, q)) :=
      Measurable.lintegral_prod_left' hR_meas
    rw [lintegral_prod_symm (fun q : ℝ × ℝ => ∫⁻ x0 : ℝ, R (x0, q)) hinner_meas.aemeasurable]
  let I0 : ℝ → ENNReal := fun x2 => ∫⁻ x1 : ℝ, A0 (x1, x2)
  let I1 : ℝ → ENNReal := fun x2 => ∫⁻ x0 : ℝ, A1 (x0, x2)
  let I2 : ℝ → ENNReal := fun x1 => ∫⁻ x0 : ℝ, A2 (x0, x1)
  have hI0_meas : Measurable I0 := Measurable.lintegral_prod_left' hA0
  have hI1_meas : Measurable I1 := Measurable.lintegral_prod_left' hA1
  have hI2_meas : Measurable I2 := Measurable.lintegral_prod_left' hA2
  -- Step 1 (x0 integral): bound ∫⁻ x0, R (x0, x1, x2)
  have hstep1 : ∀ x2 x1 : ℝ,
      ∫⁻ x0 : ℝ, R (x0, x1, x2) ≤
        I1 x2 ^ ((1 : ℝ) / 2) * (A0 (x1, x2) ^ ((1 : ℝ) / 2) * I2 x1 ^ ((1 : ℝ) / 2)) := by
    intro x2 x1
    have hpull : ∫⁻ x0 : ℝ, R (x0, x1, x2) =
        A0 (x1, x2) ^ ((1 : ℝ) / 2) *
          ∫⁻ x0 : ℝ, A1 (x0, x2) ^ ((1 : ℝ) / 2) * A2 (x0, x1) ^ ((1 : ℝ) / 2) := by
      have hm : Measurable (fun x0 : ℝ => A1 (x0, x2) ^ ((1 : ℝ) / 2) * A2 (x0, x1) ^ ((1 : ℝ) / 2)) :=
        ((hA1.comp (measurable_id.prodMk measurable_const)).pow_const _).mul
          ((hA2.comp (measurable_id.prodMk measurable_const)).pow_const _)
      simp only [R, mul_assoc]
      rw [lintegral_const_mul _ hm]
    rw [hpull]
    have hcs1 := lintegral_cs_sqrt
      (hA1.comp (measurable_id.prodMk (measurable_const (a := x2)))).aemeasurable
      (hA2.comp (measurable_id.prodMk (measurable_const (a := x1)))).aemeasurable
    calc A0 (x1, x2) ^ ((1 : ℝ) / 2) *
            ∫⁻ x0 : ℝ, A1 (x0, x2) ^ ((1 : ℝ) / 2) * A2 (x0, x1) ^ ((1 : ℝ) / 2)
        ≤ A0 (x1, x2) ^ ((1 : ℝ) / 2) * (I1 x2 ^ ((1 : ℝ) / 2) * I2 x1 ^ ((1 : ℝ) / 2)) := by
          gcongr
          simpa [I1, I2] using hcs1
      _ = I1 x2 ^ ((1 : ℝ) / 2) * (A0 (x1, x2) ^ ((1 : ℝ) / 2) * I2 x1 ^ ((1 : ℝ) / 2)) := by ring
  -- Step 2 (x1 integral): bound ∫⁻ x1, ∫⁻ x0, R (x0, x1, x2)
  have hstep2 : ∀ x2 : ℝ,
      ∫⁻ x1 : ℝ, ∫⁻ x0 : ℝ, R (x0, x1, x2) ≤
        (∫⁻ x1 : ℝ, I2 x1) ^ ((1 : ℝ) / 2) * (I0 x2 ^ ((1 : ℝ) / 2) * I1 x2 ^ ((1 : ℝ) / 2)) := by
    intro x2
    have hm1 : Measurable (fun x1 : ℝ => A0 (x1, x2) ^ ((1 : ℝ) / 2) * I2 x1 ^ ((1 : ℝ) / 2)) :=
      ((hA0.comp (measurable_id.prodMk (measurable_const (a := x2)))).pow_const _).mul
        (hI2_meas.pow_const _)
    calc ∫⁻ x1 : ℝ, ∫⁻ x0 : ℝ, R (x0, x1, x2)
        ≤ ∫⁻ x1 : ℝ, I1 x2 ^ ((1 : ℝ) / 2) *
            (A0 (x1, x2) ^ ((1 : ℝ) / 2) * I2 x1 ^ ((1 : ℝ) / 2)) :=
          lintegral_mono (fun x1 => hstep1 x2 x1)
      _ = I1 x2 ^ ((1 : ℝ) / 2) *
            ∫⁻ x1 : ℝ, A0 (x1, x2) ^ ((1 : ℝ) / 2) * I2 x1 ^ ((1 : ℝ) / 2) :=
          lintegral_const_mul _ hm1
      _ ≤ I1 x2 ^ ((1 : ℝ) / 2) * (I0 x2 ^ ((1 : ℝ) / 2) * (∫⁻ x1 : ℝ, I2 x1) ^ ((1 : ℝ) / 2)) := by
          gcongr
          simpa [I0] using lintegral_cs_sqrt
            (hA0.comp (measurable_id.prodMk (measurable_const (a := x2)))).aemeasurable
            hI2_meas.aemeasurable
      _ = (∫⁻ x1 : ℝ, I2 x1) ^ ((1 : ℝ) / 2) * (I0 x2 ^ ((1 : ℝ) / 2) * I1 x2 ^ ((1 : ℝ) / 2)) := by
          ring
  -- Step 3 (x2 integral): bound ∫⁻ x2, ∫⁻ x1, ∫⁻ x0, R (x0, x1, x2)
  have hstep3 :
      ∫⁻ x2 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x0 : ℝ, R (x0, x1, x2) ≤
        (∫⁻ x2 : ℝ, I0 x2) ^ ((1 : ℝ) / 2) *
        (∫⁻ x2 : ℝ, I1 x2) ^ ((1 : ℝ) / 2) *
        (∫⁻ x1 : ℝ, I2 x1) ^ ((1 : ℝ) / 2) := by
    calc ∫⁻ x2 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x0 : ℝ, R (x0, x1, x2)
        ≤ ∫⁻ x2 : ℝ, (∫⁻ x1 : ℝ, I2 x1) ^ ((1 : ℝ) / 2) *
            (I0 x2 ^ ((1 : ℝ) / 2) * I1 x2 ^ ((1 : ℝ) / 2)) :=
          lintegral_mono hstep2
      _ = (∫⁻ x1 : ℝ, I2 x1) ^ ((1 : ℝ) / 2) *
            ∫⁻ x2 : ℝ, I0 x2 ^ ((1 : ℝ) / 2) * I1 x2 ^ ((1 : ℝ) / 2) :=
          lintegral_const_mul _ ((hI0_meas.pow_const _).mul (hI1_meas.pow_const _))
      _ ≤ (∫⁻ x1 : ℝ, I2 x1) ^ ((1 : ℝ) / 2) *
            ((∫⁻ x2 : ℝ, I0 x2) ^ ((1 : ℝ) / 2) * (∫⁻ x2 : ℝ, I1 x2) ^ ((1 : ℝ) / 2)) := by
          gcongr
          exact lintegral_cs_sqrt hI0_meas.aemeasurable hI1_meas.aemeasurable
      _ = (∫⁻ x2 : ℝ, I0 x2) ^ ((1 : ℝ) / 2) *
          (∫⁻ x2 : ℝ, I1 x2) ^ ((1 : ℝ) / 2) *
          (∫⁻ x1 : ℝ, I2 x1) ^ ((1 : ℝ) / 2) := by ring
  have hJ0 : ∫⁻ x2 : ℝ, I0 x2 = ∫⁻ q : ℝ × ℝ, A0 q ∂(volume.prod volume) :=
    (lintegral_prod_symm A0 hA0.aemeasurable).symm
  have hJ1 : ∫⁻ x2 : ℝ, I1 x2 = ∫⁻ q : ℝ × ℝ, A1 q ∂(volume.prod volume) :=
    (lintegral_prod_symm A1 hA1.aemeasurable).symm
  have hJ2 : ∫⁻ x1 : ℝ, I2 x1 = ∫⁻ q : ℝ × ℝ, A2 q ∂(volume.prod volume) :=
    (lintegral_prod_symm A2 hA2.aemeasurable).symm
  rw [hJ0, hJ1, hJ2] at hstep3
  exact hstep0.trans (hR_split ▸ hstep3)

/-- 1D vanishing-at-infinity FTC bound: every nonnegative `C¹` function `h : ℝ → ℝ` with finite
`L¹` `lintegral` satisfies `ENNReal.ofReal (h a) ≤ ∫⁻ s : ℝ, ‖deriv h s‖ₑ` for all `a ∈ ℝ`. -/
private lemma ofReal_le_lintegral_deriv_of_lintegral_lt_top
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (_hnn : ∀ t : ℝ, 0 ≤ h t)
    (hfin : ∫⁻ t : ℝ, ENNReal.ofReal (h t) < ⊤) (a : ℝ) :
    ENNReal.ofReal (h a) ≤ ∫⁻ s : ℝ, ‖deriv h s‖ₑ := by
  have hex_small : ∀ ε > (0 : ℝ), ∃ b > a, h b < ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    have hge : ∫⁻ _t in Ioi a, ENNReal.ofReal ε ≤ ∫⁻ t : ℝ, ENNReal.ofReal (h t) :=
      calc ∫⁻ _t in Ioi a, ENNReal.ofReal ε
          ≤ ∫⁻ t in Ioi a, ENNReal.ofReal (h t) :=
            setLIntegral_mono' measurableSet_Ioi (fun t ht => ENNReal.ofReal_le_ofReal (hno t ht))
        _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (h t) := setLIntegral_le_lintegral _ _
    rw [setLIntegral_const, Real.volume_Ioi,
        ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hε)] at hge
    exact not_lt_of_ge hge hfin
  by_cases htop : ∫⁻ s : ℝ, ‖deriv h s‖ₑ = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add (fun δ hδ _ => ?_)
  obtain ⟨b, hab, hb⟩ := hex_small (δ : ℝ) (by exact_mod_cast hδ)
  have hftc : ∫ s in a..b, deriv h s = h b - h a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hh.differentiable (by simp) s).hasDerivAt)
      ((hh.continuous_deriv (by simp)).intervalIntegrable a b)
  have hbound_real : h a ≤ (δ : ℝ) + ∫ s in a..b, ‖deriv h s‖ := by
    have hnorm : ‖∫ s in a..b, deriv h s‖ ≤ ∫ s in a..b, ‖deriv h s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab.le
    rw [hftc, Real.norm_eq_abs] at hnorm
    have hsub : h a - h b ≤ |h b - h a| := by
      have := neg_le_abs (h b - h a); linarith
    linarith
  have hIoc : ∫ s in a..b, ‖deriv h s‖ = ∫ s in Ioc a b, ‖deriv h s‖ :=
    intervalIntegral.integral_of_le hab.le
  have hint_Ioc : IntegrableOn (fun s : ℝ => ‖deriv h s‖) (Ioc a b) volume :=
    ((continuous_norm.comp (hh.continuous_deriv (by simp))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hlint_le : ENNReal.ofReal (∫ s in a..b, ‖deriv h s‖) ≤ ∫⁻ s : ℝ, ‖deriv h s‖ₑ := by
    rw [hIoc, ofReal_integral_eq_lintegral_ofReal hint_Ioc (ae_of_all _ (fun _ => norm_nonneg _))]
    simp_rw [ofReal_norm]
    exact setLIntegral_le_lintegral _ _
  calc ENNReal.ofReal (h a)
      ≤ ENNReal.ofReal ((δ : ℝ) + ∫ s in a..b, ‖deriv h s‖) := ENNReal.ofReal_le_ofReal hbound_real
    _ = ENNReal.ofReal (δ : ℝ) + ENNReal.ofReal (∫ s in a..b, ‖deriv h s‖) :=
        ENNReal.ofReal_add (by positivity) (by
          rw [hIoc]; exact setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _))
    _ = (δ : ENNReal) + ENNReal.ofReal (∫ s in a..b, ‖deriv h s‖) := by
        rw [ENNReal.ofReal_coe_nnreal]
    _ ≤ (∫⁻ s : ℝ, ‖deriv h s‖ₑ) + (δ : ENNReal) := by
        rw [add_comm]; gcongr

private lemma norm_deriv_norm_sq_coord {w : ℝ³ → ℝ³} (hw : ContDiff ℝ 1 w) (i : Fin 3)
    (x0 x1 x2 : ℝ) :
    let e : ℝ³ := EuclideanSpace.single i (1 : ℝ)
    let curve : ℝ → ℝ³ := fun t => pt x0 x1 x2 + t • e
    ‖deriv (fun t : ℝ => ‖w (curve t)‖ ^ 2) 0‖ ≤
      2 * ‖w (pt x0 x1 x2)‖ * ‖iteratedFDeriv ℝ 1 w (pt x0 x1 x2)‖ := by
  intro e curve
  have hcurve : HasDerivAt curve e 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • e) ((1 : ℝ) • e) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const e
    simpa [curve] using h1.const_add (pt x0 x1 x2)
  have hc0 : curve 0 = pt x0 x1 x2 := by simp [curve]
  have hw_comp : HasDerivAt (fun t : ℝ => w (curve t))
      (fderiv ℝ w (pt x0 x1 x2) e) 0 := by
    have hd := (hw.differentiable (by simp) (pt x0 x1 x2)).hasFDerivAt
    rw [← hc0] at hd
    have hres := hd.comp_hasDerivAt 0 hcurve
    rw [hc0] at hres
    exact hres
  have hsq_eq : (fun t : ℝ => ‖w (curve t)‖ ^ 2) =
      fun t : ℝ => inner ℝ (w (curve t)) (w (curve t)) := by
    ext t; exact (real_inner_self_eq_norm_sq _).symm
  have hsq : HasDerivAt (fun t : ℝ => ‖w (curve t)‖ ^ 2)
      (inner ℝ (w (pt x0 x1 x2)) (fderiv ℝ w (pt x0 x1 x2) e) +
       inner ℝ (fderiv ℝ w (pt x0 x1 x2) e) (w (pt x0 x1 x2))) 0 := by
    rw [hsq_eq]
    simpa [hc0] using hw_comp.inner ℝ hw_comp
  rw [hsq.deriv, real_inner_comm (fderiv ℝ w (pt x0 x1 x2) e) (w (pt x0 x1 x2)), ← two_mul,
      norm_mul, Real.norm_ofNat]
  have hcs : ‖inner ℝ (fderiv ℝ w (pt x0 x1 x2) e) (w (pt x0 x1 x2))‖ ≤
      ‖w (pt x0 x1 x2)‖ * ‖fderiv ℝ w (pt x0 x1 x2) e‖ := by
    rw [real_inner_comm]
    exact norm_inner_le_norm _ _
  have hop : ‖fderiv ℝ w (pt x0 x1 x2) e‖ ≤ ‖fderiv ℝ w (pt x0 x1 x2)‖ * ‖e‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have he : ‖e‖ = 1 := by simp [e]
  rw [he, mul_one] at hop
  rw [norm_iteratedFDeriv_one]
  have hprod : ‖w (pt x0 x1 x2)‖ * ‖fderiv ℝ w (pt x0 x1 x2) e‖ ≤
      ‖w (pt x0 x1 x2)‖ * ‖fderiv ℝ w (pt x0 x1 x2)‖ :=
    mul_le_mul_of_nonneg_left hop (norm_nonneg _)
  linarith

/-- Global 3D Gagliardo-Nirenberg-Ladyzhenskaya inequality `H¹(ℝ³) ↪ L³(ℝ³)`:
for every `C¹` vector field `w : ℝ³ → ℝ³` with `L²(ℝ³)` bounds `‖w‖_{L²} ≤ C₀` and `‖Dw‖_{L²} ≤ C₁`,
`eLpNorm w 3 volume ≤ ENNReal.ofReal (Real.sqrt (2 * max C₀ 0 * max C₁ 0))`. -/
private theorem gagliardo_nirenberg_L3_R3 {w : ℝ³ → ℝ³} (hw : ContDiff ℝ 1 w)
    {C₀ C₁ : ℝ}
    (h0 : eLpNorm w 2 volume ≤ ENNReal.ofReal C₀)
    (h1 : eLpNorm (iteratedFDeriv ℝ 1 w) 2 volume ≤ ENNReal.ofReal C₁) :
    eLpNorm w 3 volume ≤ ENNReal.ofReal (Real.sqrt (2 * max C₀ 0 * max C₁ 0)) := by
  have hc0 : Continuous w := hw.continuous
  have hc1 : Continuous (iteratedFDeriv ℝ 1 w) := hw.continuous_iteratedFDeriv le_rfl
  have hm0 : Measurable (fun x : ℝ³ => ‖w x‖ₑ) := (continuous_enorm.comp hc0).measurable
  have hm1 : Measurable (fun x : ℝ³ => ‖iteratedFDeriv ℝ 1 w x‖ₑ) := (continuous_enorm.comp hc1).measurable
  -- Bound the product lintegral ∫⁻ x, 2 * ‖w x‖ₑ * ‖Dw x‖ₑ ≤ ENNReal.ofReal (2 * C₀' * C₁')
  let B : ℝ³ → ENNReal := fun x => 2 * (‖w x‖ₑ * ‖iteratedFDeriv ℝ 1 w x‖ₑ)
  have hB_meas : Measurable B := measurable_const.mul (hm0.mul hm1)
  have hB_int : ∫⁻ x : ℝ³, B x ≤ ENNReal.ofReal (2 * max C₀ 0 * max C₁ 0) := by
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume holder_two_two
      hm0.aemeasurable hm1.aemeasurable
    have h2_ne0 : (2 : ENNReal) ≠ 0 := by norm_num
    have h2_neTop : (2 : ENNReal) ≠ ⊤ := by norm_num
    have he0 := eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne0 h2_neTop (f := w) (μ := volume)
    have he1 := eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne0 h2_neTop (f := iteratedFDeriv ℝ 1 w) (μ := volume)
    have h2r : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2r] at he0 he1
    have h0' : eLpNorm w 2 volume ≤ ENNReal.ofReal (max C₀ 0) :=
      h0.trans (ENNReal.ofReal_le_ofReal (le_max_left C₀ 0))
    have h1' : eLpNorm (iteratedFDeriv ℝ 1 w) 2 volume ≤ ENNReal.ofReal (max C₁ 0) :=
      h1.trans (ENNReal.ofReal_le_ofReal (le_max_left C₁ 0))
    have hprod_le : ∫⁻ x : ℝ³, ‖w x‖ₑ * ‖iteratedFDeriv ℝ 1 w x‖ₑ ≤
        ENNReal.ofReal (max C₀ 0) * ENNReal.ofReal (max C₁ 0) := by
      calc ∫⁻ x : ℝ³, ‖w x‖ₑ * ‖iteratedFDeriv ℝ 1 w x‖ₑ
          ≤ (∫⁻ x : ℝ³, ‖w x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫⁻ x : ℝ³, ‖iteratedFDeriv ℝ 1 w x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
        _ = eLpNorm w 2 volume * eLpNorm (iteratedFDeriv ℝ 1 w) 2 volume := by rw [← he0, ← he1]
        _ ≤ ENNReal.ofReal (max C₀ 0) * ENNReal.ofReal (max C₁ 0) := by gcongr
    have h2_eq : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
    calc ∫⁻ x : ℝ³, B x
        = 2 * ∫⁻ x : ℝ³, ‖w x‖ₑ * ‖iteratedFDeriv ℝ 1 w x‖ₑ :=
          lintegral_const_mul 2 (hm0.mul hm1)
      _ ≤ 2 * (ENNReal.ofReal (max C₀ 0) * ENNReal.ofReal (max C₁ 0)) := by gcongr
      _ = ENNReal.ofReal (2 * max C₀ 0 * max C₁ 0) := by
          rw [h2_eq, ← ENNReal.ofReal_mul (le_max_right C₀ 0),
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  -- Transfer B and ‖w‖² to ℝ × (ℝ × ℝ) via cubeEquiv.symm
  let Bp : ℝ × (ℝ × ℝ) → ENNReal := fun p => B (pt p.1 p.2.1 p.2.2)
  have hBp_meas : Measurable Bp := by
    have : Bp = B ∘ cubeEquiv.symm := by ext p; simp [Bp, cubeEquiv_symm_apply]
    rw [this]; exact hB_meas.comp cubeEquiv.symm.measurable
  have hvol_prod : (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod (volume.prod volume) := rfl
  have hBp_int : ∫⁻ p : ℝ × (ℝ × ℝ), Bp p ∂(volume.prod (volume.prod volume)) = ∫⁻ x : ℝ³, B x := by
    rw [← hvol_prod]
    have hcomp := volume_preserving_cubeEquiv.symm.lintegral_comp hB_meas
    simpa [Bp, cubeEquiv_symm_apply] using hcomp
  let Gp : ℝ × (ℝ × ℝ) → ENNReal := fun p => ENNReal.ofReal (‖w (pt p.1 p.2.1 p.2.2)‖ ^ 2)
  have hGp_meas : Measurable Gp := by
    have : Gp = (fun x => ENNReal.ofReal (‖w x‖ ^ 2)) ∘ cubeEquiv.symm := by
      ext p; simp [Gp, cubeEquiv_symm_apply]
    rw [this]
    exact (ENNReal.measurable_ofReal.comp ((hc0.norm.pow 2).measurable)).comp cubeEquiv.symm.measurable
  have hGp_fin : ∫⁻ p : ℝ × (ℝ × ℝ), Gp p ∂(volume.prod (volume.prod volume)) < ⊤ := by
    rw [← hvol_prod]
    have hcomp := volume_preserving_cubeEquiv.symm.lintegral_comp
      (ENNReal.measurable_ofReal.comp (hc0.norm.pow 2).measurable)
    have hpt2 : ∀ x : ℝ³, ENNReal.ofReal (‖w x‖ ^ 2) = ‖w x‖ₑ ^ (2 : ℝ) := fun x => by
      rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm]
    have he0 := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (f := w) (μ := volume)
    have h2r : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2r] at he0
    have hlt : eLpNorm w 2 volume < ⊤ := lt_of_le_of_lt h0 ENNReal.ofReal_lt_top
    have hpow : ∫⁻ x : ℝ³, ‖w x‖ₑ ^ (2 : ℝ) = (eLpNorm w 2 volume) ^ (2 : ℝ) := by
      rw [he0, ← ENNReal.rpow_mul]; norm_num
    have hfin_x : ∫⁻ x : ℝ³, ENNReal.ofReal (‖w x‖ ^ 2) < ⊤ := by
      simp_rw [hpt2]
      rw [hpow]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
    have heq_Gp : ∫⁻ p : ℝ × (ℝ × ℝ), Gp p = ∫⁻ x : ℝ³, ENNReal.ofReal (‖w x‖ ^ 2) := by
      simpa [Gp, cubeEquiv_symm_apply] using hcomp
    rw [heq_Gp]
    exact hfin_x
  -- Define the three 1D projected lintegrals of Bp
  let A0 : ℝ × ℝ → ENNReal := fun q => ∫⁻ x0 : ℝ, Bp (x0, q.1, q.2)
  let A1 : ℝ × ℝ → ENNReal := fun q => ∫⁻ x1 : ℝ, Bp (q.1, x1, q.2)
  let A2 : ℝ × ℝ → ENNReal := fun q => ∫⁻ x2 : ℝ, Bp (q.1, q.2, x2)
  have hA0_meas : Measurable A0 := Measurable.lintegral_prod_left' hBp_meas
  have hA1_meas : Measurable A1 := by
    have hswap : Measurable (fun p : ℝ × (ℝ × ℝ) => Bp (p.2.1, p.1, p.2.2)) :=
      hBp_meas.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
    exact Measurable.lintegral_prod_left' hswap
  have hA2_meas : Measurable A2 := by
    have hswap : Measurable (fun p : ℝ × (ℝ × ℝ) => Bp (p.2.1, p.2.2, p.1)) :=
      hBp_meas.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
    exact Measurable.lintegral_prod_left' hswap
  -- Each ∫⁻ A_i = ∫⁻ Bp = ∫⁻ B
  have hA0_int : ∫⁻ q : ℝ × ℝ, A0 q ∂(volume.prod volume) = ∫⁻ x : ℝ³, B x := by
    rw [← hBp_int, lintegral_prod_symm Bp hBp_meas.aemeasurable]
  have hA1_int : ∫⁻ q : ℝ × ℝ, A1 q ∂(volume.prod volume) = ∫⁻ x : ℝ³, B x := by
    rw [← hBp_int, lintegral_prod Bp hBp_meas.aemeasurable, lintegral_prod A1 hA1_meas.aemeasurable]
    refine lintegral_congr (fun x0 => ?_)
    have h1 : Measurable (fun q : ℝ × ℝ => Bp (x0, q)) :=
      hBp_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod_symm (fun q : ℝ × ℝ => Bp (x0, q)) h1.aemeasurable]
  have hA2_int : ∫⁻ q : ℝ × ℝ, A2 q ∂(volume.prod volume) = ∫⁻ x : ℝ³, B x := by
    rw [← hBp_int, lintegral_prod Bp hBp_meas.aemeasurable, lintegral_prod A2 hA2_meas.aemeasurable]
    refine lintegral_congr (fun x0 => ?_)
    have h1 : Measurable (fun q : ℝ × ℝ => Bp (x0, q)) :=
      hBp_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod (fun q : ℝ × ℝ => Bp (x0, q)) h1.aemeasurable]
  -- A.e. bounds Gp (x0, x1, x2) ≤ A0 (x1, x2), A1 (x0, x2), A2 (x0, x1)
  have hle0 : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(volume.prod (volume.prod volume)), Gp p ≤ A0 (p.2.1, p.2.2) := by
    have hfin_fib : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), ∫⁻ x0 : ℝ, Gp (x0, q) < ⊤ := by
      apply ae_lt_top (Measurable.lintegral_prod_left' hGp_meas)
      rw [← lintegral_prod_symm Gp hGp_meas.aemeasurable]
      exact hGp_fin.ne
    have hpull := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ).prod volume)).ae hfin_fib
    filter_upwards [hpull] with p hp
    let h : ℝ → ℝ := fun t => ‖w (pt t p.2.1 p.2.2)‖ ^ 2
    have hcd : ContDiff ℝ 1 h := by
      have hline : ContDiff ℝ 1 (fun t : ℝ => pt t p.2.1 p.2.2) := by
        have : (fun t : ℝ => pt t p.2.1 p.2.2) =
            fun t => pt 0 p.2.1 p.2.2 + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
          ext t i; simpa using congrArg (fun z : ℝ³ => z i) (pt_eq_add_single_0 t 0 p.2.1 p.2.2)
        rw [this]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      have hwc : ContDiff ℝ 1 (fun t : ℝ => w (pt t p.2.1 p.2.2)) := hw.comp hline
      have hsq : h = fun t => inner ℝ (w (pt t p.2.1 p.2.2)) (w (pt t p.2.1 p.2.2)) := by
        ext t; exact (real_inner_self_eq_norm_sq _).symm
      rw [hsq]; exact hwc.inner ℝ hwc
    have h1d := ofReal_le_lintegral_deriv_of_lintegral_lt_top hcd (fun _ => sq_nonneg _) hp p.1
    refine h1d.trans (lintegral_mono (fun s => ?_))
    have hshift : deriv h s = deriv (fun t : ℝ => ‖w (pt s p.2.1 p.2.2 + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ ^ 2) 0 := by
      have hfun : (fun t : ℝ => ‖w (pt s p.2.1 p.2.2 + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ ^ 2) =
          fun t => h (s + t) := by
        ext t
        have hpt := pt_eq_add_single_0 (s + t) s p.2.1 p.2.2
        simp only [add_sub_cancel_left] at hpt
        simp only [h, hpt]
      rw [hfun, deriv_comp_const_add, add_zero]
    rw [hshift, ← ofReal_norm]
    have hbd := norm_deriv_norm_sq_coord hw 0 s p.2.1 p.2.2
    calc ENNReal.ofReal ‖deriv (fun t => ‖w (pt s p.2.1 p.2.2 + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ ^ 2) 0‖
        ≤ ENNReal.ofReal (2 * ‖w (pt s p.2.1 p.2.2)‖ * ‖iteratedFDeriv ℝ 1 w (pt s p.2.1 p.2.2)‖) :=
          ENNReal.ofReal_le_ofReal hbd
      _ = Bp (s, p.2.1, p.2.2) := by
          simp only [Bp, B, mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ENNReal.ofReal_ofNat]
  have hle1 : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(volume.prod (volume.prod volume)), Gp p ≤ A1 (p.1, p.2.2) := by
    let swap1 : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
      ((MeasurableEquiv.prodAssoc).symm.trans
        ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl ℝ))).trans
        MeasurableEquiv.prodAssoc
    have hmp1 : MeasurePreserving swap1 (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume)) := by
      have hm1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
          (volume.prod (volume.prod volume)) ((volume.prod volume).prod volume) :=
        (measurePreserving_prodAssoc (volume : Measure ℝ) volume volume).symm
      have hm2 : MeasurePreserving ((MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).prodCongr (MeasurableEquiv.refl ℝ))
          ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).prod (MeasurePreserving.id volume)
      have hm3 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
          ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
        measurePreserving_prodAssoc (volume : Measure ℝ) volume volume
      exact hm3.comp (hm2.comp hm1)
    have hfin_fib : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), ∫⁻ x1 : ℝ, Gp (q.1, x1, q.2) < ⊤ := by
      apply ae_lt_top (Measurable.lintegral_prod_left' (hGp_meas.comp swap1.measurable))
      rw [← lintegral_prod_symm _ (hGp_meas.comp swap1.measurable).aemeasurable]
      change ∫⁻ z : ℝ × (ℝ × ℝ), Gp (swap1 z) ∂(volume.prod (volume.prod volume)) ≠ ⊤
      rw [hmp1.lintegral_comp hGp_meas]
      exact hGp_fin.ne
    have hpull := hmp1.quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ).prod volume)).ae hfin_fib)
    filter_upwards [hpull] with p hp
    let h : ℝ → ℝ := fun t => ‖w (pt p.1 t p.2.2)‖ ^ 2
    have hcd : ContDiff ℝ 1 h := by
      have hline : ContDiff ℝ 1 (fun t : ℝ => pt p.1 t p.2.2) := by
        have : (fun t : ℝ => pt p.1 t p.2.2) =
            fun t => pt p.1 0 p.2.2 + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
          ext t i; simpa using congrArg (fun z : ℝ³ => z i) (pt_eq_add_single_1 p.1 t 0 p.2.2)
        rw [this]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      have hwc : ContDiff ℝ 1 (fun t : ℝ => w (pt p.1 t p.2.2)) := hw.comp hline
      have hsq : h = fun t => inner ℝ (w (pt p.1 t p.2.2)) (w (pt p.1 t p.2.2)) := by
        ext t; exact (real_inner_self_eq_norm_sq _).symm
      rw [hsq]; exact hwc.inner ℝ hwc
    have h1d := ofReal_le_lintegral_deriv_of_lintegral_lt_top hcd (fun _ => sq_nonneg _) hp p.2.1
    refine h1d.trans (lintegral_mono (fun s => ?_))
    have hshift : deriv h s = deriv (fun t : ℝ => ‖w (pt p.1 s p.2.2 + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))‖ ^ 2) 0 := by
      have hfun : (fun t : ℝ => ‖w (pt p.1 s p.2.2 + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))‖ ^ 2) =
          fun t => h (s + t) := by
        ext t
        have hpt := pt_eq_add_single_1 p.1 (s + t) s p.2.2
        simp only [add_sub_cancel_left] at hpt
        simp only [h, hpt]
      rw [hfun, deriv_comp_const_add, add_zero]
    rw [hshift, ← ofReal_norm]
    have hbd := norm_deriv_norm_sq_coord hw 1 p.1 s p.2.2
    calc ENNReal.ofReal ‖deriv (fun t => ‖w (pt p.1 s p.2.2 + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))‖ ^ 2) 0‖
        ≤ ENNReal.ofReal (2 * ‖w (pt p.1 s p.2.2)‖ * ‖iteratedFDeriv ℝ 1 w (pt p.1 s p.2.2)‖) :=
          ENNReal.ofReal_le_ofReal hbd
      _ = Bp (p.1, s, p.2.2) := by
          simp only [Bp, B, mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ENNReal.ofReal_ofNat]
  have hle2 : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(volume.prod (volume.prod volume)), Gp p ≤ A2 (p.1, p.2.1) := by
    let swap2 : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
      (MeasurableEquiv.prodAssoc).symm.trans MeasurableEquiv.prodComm
    have hmp2 : MeasurePreserving swap2 (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume)) := by
      have hm1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
          (volume.prod (volume.prod volume)) ((volume.prod volume).prod volume) :=
        (measurePreserving_prodAssoc (volume : Measure ℝ) volume volume).symm
      have hm2 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ × ℝ) (β := ℝ))
          ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
        Measure.measurePreserving_swap (μ := (volume : Measure ℝ).prod volume) (ν := volume)
      exact hm2.comp hm1
    have hfin_fib : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), ∫⁻ x2 : ℝ, Gp (q.1, q.2, x2) < ⊤ := by
      apply ae_lt_top (Measurable.lintegral_prod_left' (hGp_meas.comp swap2.symm.measurable))
      rw [← lintegral_prod_symm _ (hGp_meas.comp swap2.symm.measurable).aemeasurable]
      change ∫⁻ z : ℝ × (ℝ × ℝ), Gp (swap2.symm z) ∂(volume.prod (volume.prod volume)) ≠ ⊤
      rw [hmp2.symm.lintegral_comp hGp_meas]
      exact hGp_fin.ne
    have hpull := hmp2.quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ).prod volume)).ae hfin_fib)
    filter_upwards [hpull] with p hp
    let h : ℝ → ℝ := fun t => ‖w (pt p.1 p.2.1 t)‖ ^ 2
    have hcd : ContDiff ℝ 1 h := by
      have hline : ContDiff ℝ 1 (fun t : ℝ => pt p.1 p.2.1 t) := by
        have : (fun t : ℝ => pt p.1 p.2.1 t) =
            fun t => pt p.1 p.2.1 0 + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
          ext t i; simpa using congrArg (fun z : ℝ³ => z i) (pt_eq_add_single_2 p.1 p.2.1 t 0)
        rw [this]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      have hwc : ContDiff ℝ 1 (fun t : ℝ => w (pt p.1 p.2.1 t)) := hw.comp hline
      have hsq : h = fun t => inner ℝ (w (pt p.1 p.2.1 t)) (w (pt p.1 p.2.1 t)) := by
        ext t; exact (real_inner_self_eq_norm_sq _).symm
      rw [hsq]; exact hwc.inner ℝ hwc
    have h1d := ofReal_le_lintegral_deriv_of_lintegral_lt_top hcd (fun _ => sq_nonneg _) hp p.2.2
    refine h1d.trans (lintegral_mono (fun s => ?_))
    have hshift : deriv h s = deriv (fun t : ℝ => ‖w (pt p.1 p.2.1 s + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ ^ 2) 0 := by
      have hfun : (fun t : ℝ => ‖w (pt p.1 p.2.1 s + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ ^ 2) =
          fun t => h (s + t) := by
        ext t
        have hpt := pt_eq_add_single_2 p.1 p.2.1 (s + t) s
        simp only [add_sub_cancel_left] at hpt
        simp only [h, hpt]
      rw [hfun, deriv_comp_const_add, add_zero]
    rw [hshift, ← ofReal_norm]
    have hbd := norm_deriv_norm_sq_coord hw 2 p.1 p.2.1 s
    calc ENNReal.ofReal ‖deriv (fun t => ‖w (pt p.1 p.2.1 s + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ ^ 2) 0‖
        ≤ ENNReal.ofReal (2 * ‖w (pt p.1 p.2.1 s)‖ * ‖iteratedFDeriv ℝ 1 w (pt p.1 p.2.1 s)‖) :=
          ENNReal.ofReal_le_ofReal hbd
      _ = Bp (p.1, p.2.1, s) := by
          simp only [Bp, B, mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ENNReal.ofReal_ofNat]
  -- Combine via 3D Loomis-Whitney
  let F : ℝ × (ℝ × ℝ) → ENNReal := fun p => Gp p ^ ((3 : ℝ) / 2)
  have hF_meas : Measurable F := hGp_meas.pow_const _
  have hF_le : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(volume.prod (volume.prod volume)),
      F p ≤ A0 (p.2.1, p.2.2) ^ ((1 : ℝ) / 2) *
            A1 (p.1, p.2.2) ^ ((1 : ℝ) / 2) *
            A2 (p.1, p.2.1) ^ ((1 : ℝ) / 2) := by
    filter_upwards [hle0, hle1, hle2] with p h0p h1p h2p
    have h32 : Gp p ^ ((3 : ℝ) / 2) = Gp p ^ ((1 : ℝ) / 2) * Gp p ^ ((1 : ℝ) / 2) * Gp p ^ ((1 : ℝ) / 2) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [show F p = Gp p ^ ((3 : ℝ) / 2) from rfl, h32]
    gcongr
  have hlw := loomis_whitney_3d hA0_meas hA1_meas hA2_meas hF_meas hF_le
  rw [hA0_int, hA1_int, hA2_int] at hlw
  -- Convert ∫⁻ F back to ∫⁻ x, ‖w x‖ₑ ^ 3 and take cube root
  have hF_eq_L3 : ∫⁻ p : ℝ × (ℝ × ℝ), F p ∂(volume.prod (volume.prod volume)) =
      ∫⁻ x : ℝ³, ‖w x‖ₑ ^ (3 : ℝ) := by
    have hpt3 : ∀ x : ℝ³, ENNReal.ofReal (‖w x‖ ^ 2) ^ ((3 : ℝ) / 2) = ‖w x‖ₑ ^ (3 : ℝ) := fun x => by
      rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ofReal_norm, ← ENNReal.rpow_mul]
      norm_num
    have hcomp := volume_preserving_cubeEquiv.symm.lintegral_comp
      (hc0.measurable.enorm.pow_const (3 : ℝ))
    have heq : (fun p : ℝ × (ℝ × ℝ) => F p) = fun p => ‖w (cubeEquiv.symm p)‖ₑ ^ (3 : ℝ) := by
      ext p; simp only [F, Gp, cubeEquiv_symm_apply, hpt3]
    rw [heq]
    exact hcomp
  rw [hF_eq_L3] at hlw
  have h3_ne0 : (3 : ENNReal) ≠ 0 := by norm_num
  have h3_neTop : (3 : ENNReal) ≠ ⊤ := by norm_num
  have he3 := eLpNorm_eq_lintegral_rpow_enorm_toReal h3_ne0 h3_neTop (f := w) (μ := volume)
  have h3r : (3 : ENNReal).toReal = 3 := by norm_num
  rw [h3r] at he3
  rw [he3]
  have hB32 : (∫⁻ x : ℝ³, B x) ^ ((1 : ℝ) / 2) * (∫⁻ x : ℝ³, B x) ^ ((1 : ℝ) / 2) *
      (∫⁻ x : ℝ³, B x) ^ ((1 : ℝ) / 2) = (∫⁻ x : ℝ³, B x) ^ ((3 : ℝ) / 2) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [hB32] at hlw
  have hprod_nn : 0 ≤ 2 * max C₀ 0 * max C₁ 0 := by positivity
  calc (∫⁻ x : ℝ³, ‖w x‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ))
      ≤ ((∫⁻ x : ℝ³, B x) ^ ((3 : ℝ) / 2)) ^ (1 / (3 : ℝ)) :=
        ENNReal.rpow_le_rpow hlw (by norm_num)
    _ = (∫⁻ x : ℝ³, B x) ^ ((1 : ℝ) / 2) := by rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ ENNReal.ofReal (2 * max C₀ 0 * max C₁ 0) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hB_int (by norm_num)
    _ = ENNReal.ofReal ((2 * max C₀ 0 * max C₁ 0) ^ ((1 : ℝ) / 2)) :=
        ENNReal.ofReal_rpow_of_nonneg hprod_nn (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (2 * max C₀ 0 * max C₁ 0)) := by rw [Real.sqrt_eq_rpow]

end GagliardoNirenbergL3

section ParabolicScaling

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
  have hfin : Module.finrank ℝ ℝ³ = 3 := by simp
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

/-- Exact critical `L³(ℝ³)` scale invariance. -/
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
      ≤ ENNReal.ofReal (lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * ENNReal.ofReal (max C 0) := by
        gcongr
    _ = ENNReal.ofReal (lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2) * max C 0) :=
        (ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hlam.le _) (Real.rpow_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) 3) _))).symm

/-- Full parabolic scaling normalization from `[0, T)` to `[0, 1)`. -/
private theorem parabolic_rescale_ns_solution {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀)
    {T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hinit : ∀ x, v x 0 = u₀ x)
    (hv_cd : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_cd : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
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
      eLpNorm (iteratedFDeriv ℝ m (vs · s)) 2 volume ≤ ENNReal.ofReal C) := by
  intro lam u0s vs ps
  have hlam : 0 < lam := Real.sqrt_pos.mpr hT
  have hlam2 : lam ^ 2 = T := Real.sq_sqrt hT.le
  refine ⟨initialVelocityConditionDecay_scale hu₀ hlam, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end ParabolicScaling

/-- Unit-horizon (`T = 1`) uniform `L²(ℝ³)` kinetic energy bound. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico (0 : ℝ) 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (v · t) 2 volume ≤ ENNReal.ofReal C₀

/-- Unit-horizon (`T = 1`) uniform `H¹(ℝ³)` enstrophy bound. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico (0 : ℝ) 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C₁ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (iteratedFDeriv ℝ 1 (v · t)) 2 volume ≤ ENNReal.ofReal C₁

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 u₀ hu₀ T hT _hT1 v p ⟨hpde, hdiv, hinit, hv_cd, hp_cd, hHm⟩
  have hres := parabolic_rescale_ns_solution hu₀ hT hpde hdiv hinit hv_cd hp_cd hHm
  dsimp only at hres
  obtain ⟨hu0s, hpde_s, hdiv_s, hinit_s, hv_s, hp_s, hHm_s⟩ := hres
  set lam := Real.sqrt T
  have hlam : 0 < lam := Real.sqrt_pos.mpr hT
  let vs : ℝ³ → ℝ → ℝ³ := fun x s => lam • v (lam • x) (T * s)
  obtain ⟨C₀, hC₀⟩ := h1 _ hu0s vs _ ⟨hpde_s, hdiv_s, hinit_s, hv_s, hp_s, hHm_s⟩
  obtain ⟨C₁, hC₁⟩ := h2 _ hu0s vs _ ⟨hpde_s, hdiv_s, hinit_s, hv_s, hp_s, hHm_s⟩
  refine ⟨Real.sqrt (2 * max C₀ 0 * max C₁ 0), fun t ht => ?_⟩
  have hs : t / T ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).mpr ht.2⟩
  have hv_t : ContDiff ℝ ∞ (v · t) := slice_x_Ico hv_cd ht
  have hvs_t : ContDiff ℝ ∞ (vs · (t / T)) := slice_x_Ico hv_s hs
  have hvs_eq : (vs · (t / T)) = fun x : ℝ³ => lam • v (lam • x) t := by
    ext x; simp [vs, mul_div_cancel₀ _ hT.ne']
  rw [← eLpNorm_scale_L3_eq hv_t.continuous hlam, ← hvs_eq]
  exact gagliardo_nirenberg_L3_R3 (hvs_t.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)))
    (hC₀ (t / T) hs) (hC₁ (t / T) hs)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H1_R1
