import OMAStatements.S_mo_303813
import Mathlib

/-!
# Proof of mo-303813

Proves all eight semigroup, invariance, positivity, derivative, asymptotic,
and exact-expansion identities for the reset semigroup `P` around an invariant
probability measure `μ`.
-/

namespace OMA.P_mo_303813

open OMA.S_mo_303813 MeasureTheory Filter
open scoped Topology

private lemma integral_const_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    ∫ _ : ℝ, a ∂μ = a := by
  rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]

private lemma integral_P (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℝ → ℝ)
    (hF : Integrable F μ) (t : ℝ) :
    ∫ x, P μ t F x ∂μ = ∫ x, F x ∂μ := by
  set m : ℝ := ∫ y, F y ∂μ
  have hint1 : Integrable (fun _ : ℝ => m) μ := integrable_const m
  have hint2 : Integrable (fun x => Real.exp (-t) * (F x - m)) μ :=
    (hF.sub hint1).const_mul (Real.exp (-t))
  have heq : (fun x => P μ t F x) = (fun x => m + Real.exp (-t) * (F x - m)) := rfl
  rw [heq, integral_add hint1 hint2, integral_const_prob, integral_const_mul,
    integral_sub hF hint1, integral_const_prob]
  simp [m]

/-- Direct verification of all eight properties of the reset semigroup `P`
for a probability measure `μ`. -/
private theorem main_proof : type_of% @OMA.S_mo_303813.main := by
  intro μ hμ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF t
    exact integral_P μ F hF t
  · intro F hF s t x
    have hmP : ∫ y, P μ t F y ∂μ = ∫ y, F y ∂μ := integral_P μ F hF t
    change (∫ y, P μ t F y ∂μ) + Real.exp (-s) * (P μ t F x - ∫ y, P μ t F y ∂μ) =
      (∫ y, F y ∂μ) + Real.exp (-(s + t)) * (F x - ∫ y, F y ∂μ)
    rw [hmP]
    simp only [P]
    have hexp : Real.exp (-s) * Real.exp (-t) = Real.exp (-(s + t)) := by
      rw [← Real.exp_add]
      ring_nf
    calc (∫ y, F y ∂μ) +
          Real.exp (-s) * ((∫ y, F y ∂μ) + Real.exp (-t) * (F x - ∫ y, F y ∂μ) - ∫ y, F y ∂μ)
        = (∫ y, F y ∂μ) + (Real.exp (-s) * Real.exp (-t)) * (F x - ∫ y, F y ∂μ) := by ring
      _ = (∫ y, F y ∂μ) + Real.exp (-(s + t)) * (F x - ∫ y, F y ∂μ) := by rw [hexp]
  · intro F x
    simp [P]
  · intro t x
    simp [P]
  · intro F hF hFnn t ht x
    set m : ℝ := ∫ y, F y ∂μ
    have hm : 0 ≤ m := integral_nonneg hFnn
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have hexp_nn : 0 ≤ Real.exp (-t) := Real.exp_nonneg (-t)
    have hsplit : P μ t F x = (1 - Real.exp (-t)) * m + Real.exp (-t) * F x := by
      simp only [P, m]
      ring
    rw [hsplit]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hexp_le) hm) (mul_nonneg hexp_nn (hFnn x))
  · intro F x t
    set c : ℝ := F x - ∫ y, F y ∂μ
    have hd : HasDerivAt (fun u => (∫ y, F y ∂μ) + Real.exp (-u) * c)
        (0 + (Real.exp (-t) * (-1)) * c) t :=
      (hasDerivAt_const t (∫ y, F y ∂μ)).add (((hasDerivAt_neg t).exp).mul_const c)
    have hfn : (fun u => (∫ y, F y ∂μ) + Real.exp (-u) * c) = (fun u => P μ u F x) := rfl
    have hder : 0 + (Real.exp (-t) * (-1)) * c = -correction μ t F x := by
      simp only [correction, c]
      ring
    rw [hfn, hder] at hd
    exact hd
  · intro F x
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (F x - ∫ y, F y ∂μ)
    simpa [correction] using h0
  · intro F t x
    simp [P, correction]

end OMA.P_mo_303813

theorem OMA.solution : type_of% @OMA.S_mo_303813.main := OMA.P_mo_303813.main_proof
