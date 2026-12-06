import OMAStatements.S_mo_101867
import Mathlib

/-!
On a probability space `(∫ f)² ≤ ∫ f²` (expand `∫ (f - ∫ f)² ≥ 0`). A minimizer `a₀` has
`L a₀ = c` a.e., so `∫ L a₀² = c²` is minimal; conversely `(∫ L a)² ≤ ∫ L a² ≤ c²` forces
`∫ L a ≤ c`. Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_101867

open MeasureTheory

lemma sq_integral_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set m := ∫ x, f x ∂μ with hm
  have h0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have e : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - (2 * m) * f x) + m ^ 2 := by
    funext x; ring
  have hlin : Integrable (fun x => (2 * m) * f x) μ := hf.const_mul _
  have : ∫ x, (f x - m) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) - 2 * m * m + m ^ 2 := by
    have hA : Integrable (fun x => f x ^ 2 - (2 * m) * f x) μ := hf2.sub hlin
    rw [e, integral_add hA (integrable_const _), integral_sub hf2 hlin,
      integral_const_mul, integral_const]
    simp [hm]
  nlinarith

lemma integral_ae_const {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (c : ℝ) (hc : f =ᵐ[μ] fun _ => c) :
    ∫ x, f x ∂μ = c ∧ ∫ x, f x ^ 2 ∂μ = c ^ 2 := by
  constructor
  · rw [integral_congr_ae hc]; simp
  · have : (fun x => f x ^ 2) =ᵐ[μ] fun _ => c ^ 2 := hc.mono (fun x hx => by simp [hx])
    rw [integral_congr_ae this]; simp

end OMA.P_mo_101867

open OMA.P_mo_101867 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hint hint2 hnn hex hconst a
  obtain ⟨a0, ha0⟩ := hex
  obtain ⟨c, hc⟩ := hconst a0 ha0
  obtain ⟨hI, hI2⟩ := integral_ae_const μ (L a0) c hc
  have jensen : ∀ b, (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ :=
    fun b => sq_integral_le μ (L b) (hint b) (hint2 b)
  have hnonneg : ∀ b, 0 ≤ ∫ x, L b x ∂μ := fun b => integral_nonneg_of_ae (hnn b)
  have hc0 : 0 ≤ c := hI ▸ hnonneg a0
  constructor
  · intro ha b
    have h1 : ∫ x, L a x ∂μ = c := by
      have := ha a0
      have := ha0 a
      linarith
    obtain ⟨c', hc'⟩ := hconst a ha
    obtain ⟨hJ, hJ2⟩ := integral_ae_const μ (L a) c' hc'
    have hcc : c' = c := by linarith
    have hb : c ≤ ∫ x, L b x ∂μ := h1 ▸ ha b
    calc ∫ x, L a x ^ 2 ∂μ = c ^ 2 := by rw [hJ2, hcc]
      _ ≤ (∫ x, L b x ∂μ) ^ 2 := by nlinarith
      _ ≤ ∫ x, L b x ^ 2 ∂μ := jensen b
  · intro ha b
    have h1 : (∫ x, L a x ∂μ) ^ 2 ≤ c ^ 2 := (jensen a).trans (hI2 ▸ ha a0)
    have h2 : ∫ x, L a x ∂μ ≤ c := by nlinarith [hnonneg a]
    calc ∫ x, L a x ∂μ ≤ c := h2
      _ = ∫ x, L a0 x ∂μ := hI.symm
      _ ≤ ∫ x, L b x ∂μ := ha0 b
