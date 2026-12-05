import OMAStatements.S_mo_274992
import Mathlib

/-!
# Proof of `OMA.S_mo_274992.main`

If `K q` is within `L¹(0, ∞)` distance `r < 1` of a rank-one kernel `a q * b p`, define the
bounded linear functional `L(φ) = ∫ p in (0, ∞), b p * φ p`.
For any fixed point `φ ∈ C₀(ℝ, ℝ)` with `L(φ) = 0`, subtracting `a q * L(φ) = 0` gives
`‖φ q‖ ≤ r * ‖φ‖` for all `q`, forcing `‖φ‖ ≤ r * ‖φ‖` and hence `φ = 0`.
Thus `f ≠ 0` has `L(f) ≠ 0`, and `φ = g - (L(g) / L(f)) • f` is a fixed point with `L(φ) = 0`,
yielding `g = (L(g) / L(f)) • f`.
-/

namespace OMA.P_mo_274992

open Set MeasureTheory
open scoped ZeroAtInfty

private lemma integrableOn_mul_c0 (u : ℝ → ℝ) (hu : IntegrableOn u (Ioi (0 : ℝ)))
    (φ : C₀(ℝ, ℝ)) : IntegrableOn (fun p => u p * φ p) (Ioi (0 : ℝ)) := by
  refine Integrable.mono' (hu.norm.const_mul ‖φ‖)
    (hu.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm ‖φ‖]
  exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm φ.toBCF p)
    (abs_nonneg _)

private lemma fixed_eq_zero_of_integral_eq_zero
    (K : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : IntegrableOn b (Ioi (0 : ℝ)))
    (hK : ∀ q, IntegrableOn (K q) (Ioi (0 : ℝ)))
    (herr : ∀ q, (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) ≤ r)
    (φ : C₀(ℝ, ℝ)) (hφ_fix : OMA.S_mo_274992.fixed K φ)
    (hφ_zero : (∫ p in Ioi (0 : ℝ), b p * φ p) = 0) :
    φ = 0 := by
  have hbound : ∀ q : ℝ, ‖φ q‖ ≤ r * ‖φ‖ := by
    intro q
    have hdiff_int : IntegrableOn (fun p => K q p - a q * b p) (Ioi (0 : ℝ)) :=
      (hK q).sub (hb.const_mul (a q))
    have h1_int : IntegrableOn (fun p => (K q p - a q * b p) * φ p) (Ioi (0 : ℝ)) :=
      integrableOn_mul_c0 _ hdiff_int φ
    have h2_int : IntegrableOn (fun p => a q * (b p * φ p)) (Ioi (0 : ℝ)) :=
      (integrableOn_mul_c0 b hb φ).const_mul (a q)
    have hsplit :
        (fun p => K q p * φ p) =
          fun p => (K q p - a q * b p) * φ p + a q * (b p * φ p) := by
      ext p
      ring
    have hφ_eq : φ q = ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * φ p := by
      have hfix := (hφ_fix q).symm
      rw [hsplit, integral_add h1_int h2_int, integral_const_mul, hφ_zero, mul_zero,
        add_zero] at hfix
      exact hfix
    rw [hφ_eq]
    have hle1 : ‖∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * φ p‖ ≤
        ∫ p in Ioi (0 : ℝ), ‖(K q p - a q * b p) * φ p‖ :=
      norm_integral_le_integral_norm _
    have hle2 : (∫ p in Ioi (0 : ℝ), ‖(K q p - a q * b p) * φ p‖) ≤
        ∫ p in Ioi (0 : ℝ), |K q p - a q * b p| * ‖φ‖ := by
      refine integral_mono h1_int.norm (hdiff_int.norm.mul_const ‖φ‖) fun p => ?_
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm φ.toBCF p)
        (abs_nonneg _)
    have heq3 : (∫ p in Ioi (0 : ℝ), |K q p - a q * b p| * ‖φ‖) =
        (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) * ‖φ‖ :=
      integral_mul_const _ _
    have hle4 : (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) * ‖φ‖ ≤ r * ‖φ‖ :=
      mul_le_mul_of_nonneg_right (herr q) (norm_nonneg φ)
    exact hle1.trans (hle2.trans (heq3 ▸ hle4))
  have hnorm_le : ‖φ‖ ≤ r * ‖φ‖ :=
    (BoundedContinuousFunction.norm_le (f := φ.toBCF)
      (mul_nonneg hr0 (norm_nonneg φ))).mpr hbound
  have hnorm_zero : ‖φ‖ = 0 := by
    have h0 : 0 ≤ ‖φ‖ := norm_nonneg φ
    nlinarith
  exact norm_eq_zero.mp hnorm_zero

private lemma fixed_sub_smul (K : ℝ → ℝ → ℝ)
    (hK : ∀ q, IntegrableOn (K q) (Ioi (0 : ℝ)))
    (f g : C₀(ℝ, ℝ)) (hf : OMA.S_mo_274992.fixed K f) (hg : OMA.S_mo_274992.fixed K g)
    (c : ℝ) : OMA.S_mo_274992.fixed K (g - c • f) := by
  intro q
  have h1 := integrableOn_mul_c0 (K q) (hK q) g
  have h2 := (integrableOn_mul_c0 (K q) (hK q) f).const_mul c
  have hrew : (fun p => K q p * (g - c • f) p) = fun p => K q p * g p - c * (K q p * f p) := by
    ext p
    simp [mul_sub]
    ring
  rw [hrew, integral_sub h1 h2, integral_const_mul, hg q, hf q]
  simp

private lemma solution_aux : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr0 hr1 hb hK herr f g hf hg hf_ne
  let Lf : ℝ := ∫ p in Ioi (0 : ℝ), b p * f p
  let Lg : ℝ := ∫ p in Ioi (0 : ℝ), b p * g p
  have hLf_ne : Lf ≠ 0 := by
    intro h0
    exact hf_ne (fixed_eq_zero_of_integral_eq_zero K a b r hr0 hr1 hb hK herr f hf h0)
  let c : ℝ := Lg / Lf
  refine ⟨c, ?_⟩
  have hφ_fix : OMA.S_mo_274992.fixed K (g - c • f) :=
    fixed_sub_smul K hK f g hf hg c
  have hφ_L : (∫ p in Ioi (0 : ℝ), b p * (g - c • f) p) = 0 := by
    have h1 := integrableOn_mul_c0 b hb g
    have h2 := (integrableOn_mul_c0 b hb f).const_mul c
    have hrew : (fun p => b p * (g - c • f) p) = fun p => b p * g p - c * (b p * f p) := by
      ext p
      simp [mul_sub]
      ring
    rw [hrew, integral_sub h1 h2, integral_const_mul]
    change Lg - c * Lf = 0
    dsimp [c]
    field_simp [hLf_ne]
    ring
  have hsub0 := fixed_eq_zero_of_integral_eq_zero K a b r hr0 hr1 hb hK herr (g - c • f) hφ_fix hφ_L
  exact sub_eq_zero.mp hsub0

end OMA.P_mo_274992

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := OMA.P_mo_274992.solution_aux
