import OMAStatements.S_mo_274992
import Mathlib

namespace OMA.W264

open MeasureTheory Set
open scoped ZeroAtInfty

lemma pt_le (v : C₀(ℝ, ℝ)) (x : ℝ) : |v x| ≤ ‖v‖ := by
  have := BoundedContinuousFunction.norm_coe_le_norm v.toBCF x
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at this
  simpa using this

lemma intOn (F : ℝ → ℝ) (hF : IntegrableOn F (Ioi (0:ℝ))) (v : C₀(ℝ, ℝ)) :
    IntegrableOn (fun p => F p * v p) (Ioi (0:ℝ)) :=
  Integrable.mul_bdd (c := ‖v‖) hF v.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using pt_le v x)

lemma bnd (D : ℝ → ℝ) (r : ℝ) (hD : IntegrableOn D (Ioi (0:ℝ)))
    (hr : (∫ p in Ioi (0 : ℝ), |D p|) ≤ r) (v : C₀(ℝ, ℝ)) :
    |∫ p in Ioi (0 : ℝ), D p * v p| ≤ r * ‖v‖ := by
  have h1 : ‖∫ p in Ioi (0 : ℝ), D p * v p‖ ≤ ∫ p in Ioi (0 : ℝ), |D p| * ‖v‖ := by
    refine norm_integral_le_of_norm_le (hD.abs.mul_const _) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (pt_le v p) (abs_nonneg _)
  rw [integral_mul_const] at h1
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

lemma zero_of (r : ℝ) (hr1 : r < 1) (v : C₀(ℝ, ℝ)) (h : ∀ q, |v q| ≤ r * ‖v‖) : v = 0 := by
  have hr0 : ‖v‖ ≤ r * ‖v‖ := by
    by_cases hv : ‖v‖ = 0
    · rw [hv]; simp
    have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    have : 0 ≤ r * ‖v‖ := le_trans (abs_nonneg _) (h 0)
    calc ‖v‖ = ‖v.toBCF‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.symm
      _ ≤ r * ‖v‖ := (BoundedContinuousFunction.norm_le this).2 (fun x => by simpa using h x)
  have : ‖v‖ = 0 := by
    have := norm_nonneg v
    nlinarith
  exact norm_eq_zero.mp this

theorem aux : ∀ (K : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (r : ℝ),
    0 ≤ r → r < 1 →
    IntegrableOn b (Ioi (0 : ℝ)) →
    (∀ q, IntegrableOn (K q) (Ioi (0 : ℝ))) →
    (∀ q, (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) ≤ r) →
    ∀ f g : C₀(ℝ, ℝ), OMA.S_mo_274992.fixed K f → OMA.S_mo_274992.fixed K g → f ≠ 0 →
      ∃ c : ℝ, g = c • f := by
  intro K a b r hr0 hr1 hb hK hD f g hf hg hf0
  have hDi : ∀ q, IntegrableOn (fun p => K q p - a q * b p) (Ioi (0:ℝ)) :=
    fun q => (hK q).sub (hb.const_mul (a q))
  -- decomposition
  have dec : ∀ v : C₀(ℝ, ℝ), ∀ q,
      (∫ p in Ioi (0 : ℝ), K q p * v p) =
        a q * (∫ p in Ioi (0 : ℝ), b p * v p) + ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * v p := by
    intro v q
    have e : (fun p => (K q p - a q * b p) * v p) = fun p => K q p * v p - a q * (b p * v p) := by
      funext p; ring
    rw [e, integral_sub (intOn _ (hK q) v) ((intOn _ hb v).const_mul _), integral_const_mul]
    ring
  have hf' : ∀ q, a q * (∫ p in Ioi (0 : ℝ), b p * f p) +
      (∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * f p) = f q := fun q => by rw [← dec f q]; exact hf q
  have hg' : ∀ q, a q * (∫ p in Ioi (0 : ℝ), b p * g p) +
      (∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * g p) = g q := fun q => by rw [← dec g q]; exact hg q
  generalize (∫ p in Ioi (0 : ℝ), b p * f p) = Lf at hf'
  generalize (∫ p in Ioi (0 : ℝ), b p * g p) = Lg at hg'
  by_cases hL : Lf = 0
  · exfalso
    apply hf0
    apply zero_of r hr1 f
    intro q
    have := hf' q
    rw [hL, mul_zero, zero_add] at this
    rw [← this]
    exact bnd _ r (hDi q) (hD q) f
  · refine ⟨Lg / Lf, ?_⟩
    set u : C₀(ℝ, ℝ) := Lg • f - Lf • g
    have hu : ∀ q, u q = Lg * f q - Lf * g q := by
      intro q; simp [u]
    have u0 : u = 0 := by
      apply zero_of r hr1 u
      intro q
      have e1 := hf' q
      have e2 := hg' q
      have : u q = ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * u p := by
        have e : (fun p => (K q p - a q * b p) * u p) =
            fun p => Lg * ((K q p - a q * b p) * f p) - Lf * ((K q p - a q * b p) * g p) := by
          funext p; rw [hu]; ring
        rw [e, integral_sub ((intOn _ (hDi q) f).const_mul _) ((intOn _ (hDi q) g).const_mul _),
          integral_const_mul, integral_const_mul, hu, ← e1, ← e2]
        ring
      rw [this]
      exact bnd _ r (hDi q) (hD q) u
    ext q
    have := hu q
    rw [u0] at this
    simp only [ZeroAtInftyContinuousMap.zero_apply] at this
    simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
    field_simp
    linarith

end OMA.W264

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := OMA.W264.aux
