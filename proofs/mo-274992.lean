import OMAStatements.S_mo_274992
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-274992`: Simplicity of the fixed space of a half-line integral operator

Let `μ` be Lebesgue measure restricted to `(0, ∞)`. For any `h ∈ C₀(ℝ, ℝ)`, boundedness and
continuity of `h` ensure that `p ↦ u p * h p` is `μ`-integrable whenever `u` is. Define the
linear functional `Φ h := ∫ p in Ioi 0, b p * h p`. If `h` is fixed by the integral operator
with kernel `K` and `Φ h = 0`, then for every `q : ℝ`,
`h q = ∫ p in Ioi 0, (K q p - a q * b p) * h p`, so `‖h q‖ ≤ r * ‖h‖`. Taking the supremum
over `q` gives `‖h‖ ≤ r * ‖h‖`, which forces `h = 0` since `r < 1`. Applying this to
`h = g - (Φ g / Φ f) • f` (using `Φ f ≠ 0` since `f ≠ 0`) yields `g = (Φ g / Φ f) • f`.
-/

open Set MeasureTheory
open scoped ZeroAtInfty

private lemma integrableOn_mul_c0 {u : ℝ → ℝ} (hu : IntegrableOn u (Ioi (0 : ℝ)))
    (h : C₀(ℝ, ℝ)) : IntegrableOn (fun p => u p * h p) (Ioi (0 : ℝ)) := by
  have hbdd : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))), ‖h p‖ ≤ ‖h‖ :=
    Filter.Eventually.of_forall fun p =>
      (h.toBCF.norm_coe_le_norm p).trans_eq h.norm_toBCF_eq_norm
  have h1 : Integrable (fun p => h p * u p) (volume.restrict (Ioi (0 : ℝ))) :=
    hu.bdd_mul h.continuous.aestronglyMeasurable hbdd
  exact h1.congr (Filter.Eventually.of_forall fun p => mul_comm (h p) (u p))

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr0 hr1 hb hK herr f g hf hg hf0
  let Φ : C₀(ℝ, ℝ) → ℝ := fun h => ∫ p in Ioi (0 : ℝ), b p * h p
  have huniq : ∀ h : C₀(ℝ, ℝ), OMA.S_mo_274992.fixed K h → Φ h = 0 → h = 0 := by
    intro h hh hΦ
    dsimp only [Φ] at hΦ
    have hnorm : ‖h‖ ≤ r * ‖h‖ := by
      rw [← h.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hr0 (norm_nonneg h))).mpr ?_
      intro q
      change ‖h q‖ ≤ r * ‖h‖
      have hKh : IntegrableOn (fun p => K q p * h p) (Ioi (0 : ℝ)) :=
        integrableOn_mul_c0 (hK q) h
      have hbh : IntegrableOn (fun p => b p * h p) (Ioi (0 : ℝ)) :=
        integrableOn_mul_c0 hb h
      have hdiff_int : IntegrableOn (fun p => K q p - a q * b p) (Ioi (0 : ℝ)) :=
        (hK q).sub (hb.const_mul (a q))
      have hdiff_h : IntegrableOn (fun p => (K q p - a q * b p) * h p) (Ioi (0 : ℝ)) :=
        integrableOn_mul_c0 hdiff_int h
      have hhq : h q = ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p := by
        calc
          h q = ∫ p in Ioi (0 : ℝ), K q p * h p := (hh q).symm
          _ = (∫ p in Ioi (0 : ℝ), K q p * h p) - a q * (∫ p in Ioi (0 : ℝ), b p * h p) := by
            rw [hΦ, mul_zero, sub_zero]
          _ = (∫ p in Ioi (0 : ℝ), K q p * h p) -
                ∫ p in Ioi (0 : ℝ), a q * (b p * h p) := by
            rw [integral_const_mul]
          _ = ∫ p in Ioi (0 : ℝ), (K q p * h p - a q * (b p * h p)) := by
            rw [← integral_sub hKh (hbh.const_mul (a q))]
          _ = ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p := by
            congr 1
            ext p
            ring
      have hnorm_abs_int : IntegrableOn (fun p => |K q p - a q * b p| * ‖h‖) (Ioi (0 : ℝ)) := by
        have h1 : IntegrableOn (fun p => ‖K q p - a q * b p‖ * ‖h‖) (Ioi (0 : ℝ)) :=
          hdiff_int.norm.mul_const ‖h‖
        simpa only [Real.norm_eq_abs] using h1
      calc
        ‖h q‖ = ‖∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p‖ := by rw [hhq]
        _ ≤ ∫ p in Ioi (0 : ℝ), ‖(K q p - a q * b p) * h p‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ p in Ioi (0 : ℝ), |K q p - a q * b p| * ‖h‖ := by
          refine integral_mono hdiff_h.norm hnorm_abs_int fun p => ?_
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            ((h.toBCF.norm_coe_le_norm p).trans_eq h.norm_toBCF_eq_norm) (abs_nonneg _)
        _ = (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) * ‖h‖ := integral_mul_const _ _
        _ ≤ r * ‖h‖ := mul_le_mul_of_nonneg_right (herr q) (norm_nonneg h)
    have hzero : ‖h‖ = 0 := by nlinarith [norm_nonneg h]
    exact norm_eq_zero.mp hzero
  have hΦf : Φ f ≠ 0 := by
    intro h0
    exact hf0 (huniq f hf h0)
  let c : ℝ := Φ g / Φ f
  refine ⟨c, ?_⟩
  have hfix : OMA.S_mo_274992.fixed K (g - c • f) := by
    intro q
    have hKg : IntegrableOn (fun p => K q p * g p) (Ioi (0 : ℝ)) :=
      integrableOn_mul_c0 (hK q) g
    have hKf : IntegrableOn (fun p => K q p * f p) (Ioi (0 : ℝ)) :=
      integrableOn_mul_c0 (hK q) f
    calc
      ∫ p in Ioi (0 : ℝ), K q p * (g - c • f) p
        = ∫ p in Ioi (0 : ℝ), (K q p * g p - c * (K q p * f p)) := by
          congr 1
          ext p
          rw [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
          ring
      _ = (∫ p in Ioi (0 : ℝ), K q p * g p) - ∫ p in Ioi (0 : ℝ), c * (K q p * f p) :=
        integral_sub hKg (hKf.const_mul c)
      _ = (∫ p in Ioi (0 : ℝ), K q p * g p) - c * ∫ p in Ioi (0 : ℝ), K q p * f p := by
        rw [integral_const_mul]
      _ = g q - c * f q := by rw [hg q, hf q]
      _ = (g - c • f) q := by
        rw [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
  have hΦsub : Φ (g - c • f) = 0 := by
    have hbg : IntegrableOn (fun p => b p * g p) (Ioi (0 : ℝ)) :=
      integrableOn_mul_c0 hb g
    have hbf : IntegrableOn (fun p => b p * f p) (Ioi (0 : ℝ)) :=
      integrableOn_mul_c0 hb f
    dsimp only [Φ]
    calc
      ∫ p in Ioi (0 : ℝ), b p * (g - c • f) p
        = ∫ p in Ioi (0 : ℝ), (b p * g p - c * (b p * f p)) := by
          congr 1
          ext p
          rw [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
          ring
      _ = (∫ p in Ioi (0 : ℝ), b p * g p) - ∫ p in Ioi (0 : ℝ), c * (b p * f p) :=
        integral_sub hbg (hbf.const_mul c)
      _ = (∫ p in Ioi (0 : ℝ), b p * g p) - c * ∫ p in Ioi (0 : ℝ), b p * f p := by
        rw [integral_const_mul]
      _ = 0 := by
        dsimp only [Φ] at hΦf
        dsimp only [c, Φ]
        rw [div_mul_cancel₀ _ hΦf, sub_self]
  exact sub_eq_zero.mp (huniq (g - c • f) hfix hΦsub)
