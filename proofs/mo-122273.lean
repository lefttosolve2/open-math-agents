import OMAStatements.S_mo_122273
import Mathlib

/-!
Proof: the linear map `L (s, t) = s • P₁ + t • P₂` maps the standard simplex `S` onto the
triangle with Jacobian `P₁ × P₂`. If it vanishes the triangle is a null set; otherwise the change
of variables formula reduces the integral to `|P₁ × P₂| * ∫_S (s² A + 2 s t B + t² C)`, which
Fubini and the fundamental theorem of calculus evaluate to `|P₁ × P₂| * (A + B + C) / 12`.
-/

open OMA.S_mo_122273

namespace OMA.P_mo_122273

open MeasureTheory Set

def S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

lemma S_closed : IsClosed S :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

lemma S_compact : IsCompact S := by
  apply ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset S_closed
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

lemma hd4 (a b c d y : ℝ) :
    HasDerivAt (fun y => a * y + b * y ^ 2 + c * y ^ 3 + d * y ^ 4)
      (a + 2 * b * y + 3 * c * y ^ 2 + 4 * d * y ^ 3) y := by
  have := ((((hasDerivAt_id y).const_mul a).add (((hasDerivAt_id y).pow 2).const_mul b)).add
    (((hasDerivAt_id y).pow 3).const_mul c)).add (((hasDerivAt_id y).pow 4).const_mul d)
  exact this.congr_deriv (by simp; ring)

lemma inner_int (A B C x : ℝ) :
    ∫ y in (0:ℝ)..(1 - x), (x ^ 2 * A + 2 * x * y * B + y ^ 2 * C) =
      C / 3 + (B - C) * x + (A - 2 * B + C) * x ^ 2 + (-A + B - C / 3) * x ^ 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (x ^ 2 * A) * y + (x * B) * y ^ 2 + (C / 3) * y ^ 3 + 0 * y ^ 4)
    (fun y _ => (hd4 (x ^ 2 * A) (x * B) (C / 3) 0 y).congr_deriv (by ring))
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma outer_int (A B C : ℝ) :
    ∫ x in (0:ℝ)..1, (C / 3 + (B - C) * x + (A - 2 * B + C) * x ^ 2 + (-A + B - C / 3) * x ^ 3) =
      (A + B + C) / 12 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hd4 (C / 3) ((B - C) / 2) ((A - 2 * B + C) / 3) ((-A + B - C / 3) / 4) y |>.congr_deriv (by ring))
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma S_int (A B C : ℝ) :
    ∫ p in S, (p.1 ^ 2 * A + 2 * p.1 * p.2 * B + p.2 ^ 2 * C) = (A + B + C) / 12 := by
  have hS : MeasurableSet S := S_closed.measurableSet
  have hint : Integrable (S.indicator fun p : ℝ × ℝ => p.1 ^ 2 * A + 2 * p.1 * p.2 * B + p.2 ^ 2 * C)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ => p.1 ^ 2 * A + 2 * p.1 * p.2 * B + p.2 ^ 2 * C).continuousOn.integrableOn_compact
      S_compact).integrable_indicator hS
  rw [← integral_indicator hS, Measure.volume_eq_prod, integral_prod _ hint]
  have key : ∀ x : ℝ, ∫ y, S.indicator (fun p : ℝ × ℝ => p.1 ^ 2 * A + 2 * p.1 * p.2 * B + p.2 ^ 2 * C) (x, y) =
      (Icc (0:ℝ) 1).indicator (fun x => ∫ y in (0:ℝ)..(1 - x), (x ^ 2 * A + 2 * x * y * B + y ^ 2 * C)) x := by
    intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hx]
      have : (fun y => S.indicator (fun p : ℝ × ℝ => p.1 ^ 2 * A + 2 * p.1 * p.2 * B + p.2 ^ 2 * C) (x, y)) =
          (Icc 0 (1 - x)).indicator (fun y => x ^ 2 * A + 2 * x * y * B + y ^ 2 * C) := by
        funext y
        by_cases hy : y ∈ Icc 0 (1 - x)
        · rw [indicator_of_mem hy, indicator_of_mem]
          exact ⟨hx.1, hy.1, by linarith [hy.2]⟩
        · rw [indicator_of_notMem hy, indicator_of_notMem]
          rintro ⟨h1, h2, h3⟩
          exact hy ⟨h2, by simp only at h3; linarith⟩
      rw [this, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hx.2])]
    · rw [indicator_of_notMem hx]
      have : (fun y => S.indicator (fun p : ℝ × ℝ => p.1 ^ 2 * A + 2 * p.1 * p.2 * B + p.2 ^ 2 * C) (x, y)) =
          fun _ => 0 := by
        funext y
        rw [indicator_of_notMem]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨h1, by simp only at h3; linarith⟩
      rw [this, integral_zero]
  simp_rw [key]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [inner_int]
  exact outer_int A B C

def L (P₁ P₂ : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P₁ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight P₂

lemma L_apply (P₁ P₂ p : ℝ × ℝ) : L P₁ P₂ p = p.1 • P₁ + p.2 • P₂ := by
  simp [L]

lemma tri_eq (P₁ P₂ : ℝ × ℝ) : triangle P₁ P₂ = L P₁ P₂ '' S := by
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨(s, t), ⟨hs, ht, hst⟩, by rw [L_apply]⟩
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨p.1, p.2, h1, h2, h3, by rw [L_apply]⟩

lemma L_det (P₁ P₂ : ℝ × ℝ) :
    LinearMap.det (L P₁ P₂ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = P₁.1 * P₂.2 - P₁.2 * P₂.1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, L]
  ring

end OMA.P_mo_122273

open OMA.P_mo_122273 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  intro P₁ P₂
  rw [tri_eq]
  by_cases hd : P₁.1 * P₂.2 - P₁.2 * P₂.1 = 0
  · rw [setIntegral_measure_zero, hd]
    · simp
    · rw [Measure.addHaar_image_continuousLinearMap, L_det, hd]
      simp
  · have hinj : Function.Injective (L P₁ P₂) := by
      have hu : IsUnit (L P₁ P₂ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
        rw [LinearMap.isUnit_iff_isUnit_det, L_det]
        exact isUnit_iff_ne_zero.mpr hd
      exact ((Module.End.isUnit_iff _).mp hu).1
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume S_closed.measurableSet
      (fun x _ => (L P₁ P₂).hasFDerivAt.hasFDerivWithinAt) hinj.injOn]
    have hpt : ∀ x : ℝ × ℝ, (L P₁ P₂ x).1 ^ 2 + (L P₁ P₂ x).2 ^ 2 =
        x.1 ^ 2 * (P₁.1 ^ 2 + P₁.2 ^ 2) + 2 * x.1 * x.2 * (P₁.1 * P₂.1 + P₁.2 * P₂.2) +
          x.2 ^ 2 * (P₂.1 ^ 2 + P₂.2 ^ 2) := by
      intro x
      rw [L_apply]
      simp
      ring
    simp_rw [hpt, smul_eq_mul]
    rw [integral_const_mul, S_int, ContinuousLinearMap.det, L_det]
    ring

