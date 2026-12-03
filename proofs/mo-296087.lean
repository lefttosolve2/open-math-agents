import OMAStatements.S_mo_296087
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_296087

open MeasureTheory

private theorem w_main : ∀ (n : ℕ), 0 < n → ∀ (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Fin n → Ω → ℝ) (p : Fin n → ℝ),
    (∀ i, Integrable (w i) μ) →
    (∀ᵐ ω ∂μ, ∑ i, w i ω = 1) →
    (∀ i j, (∫ ω, w i ω ∂μ) = ∫ ω, w j ω ∂μ) →
    (∫ ω, ∑ i, p i * w i ω ∂μ) = (∑ i, p i) / (n : ℝ) := by
  intro n hn Ω _ μ _ w p hw_int hw_sum hw_eq
  let i₀ : Fin n := ⟨0, hn⟩
  let c : ℝ := ∫ ω, w i₀ ω ∂μ
  have hwi : ∀ i : Fin n, (∫ ω, w i ω ∂μ) = c := fun i => hw_eq i i₀
  have hsum_int : (∑ i : Fin n, ∫ ω, w i ω ∂μ) = 1 := by
    rw [← integral_finset_sum Finset.univ (fun i _ => hw_int i)]
    have hcongr : (∫ ω, ∑ i : Fin n, w i ω ∂μ) = ∫ _ω, (1 : ℝ) ∂μ :=
      integral_congr_ae hw_sum
    rw [hcongr]
    simp
  have hnc : (n : ℝ) * c = 1 := by
    have h1 : (∑ _i : Fin n, c) = 1 := by
      simpa [hwi] using hsum_int
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hc : c = (n : ℝ)⁻¹ := by
    have := congrArg (fun t => (n : ℝ)⁻¹ * t) hnc
    simpa [← mul_assoc, inv_mul_cancel₀ hn_ne] using this
  have hpw_int : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun ω => p i * w i ω) μ :=
    fun i _ => (hw_int i).const_mul (p i)
  rw [integral_finset_sum Finset.univ hpw_int]
  simp_rw [integral_const_mul, hwi, hc, ← Finset.sum_mul, div_eq_mul_inv]

end OMA.S_mo_296087

theorem OMA.solution : type_of% @OMA.S_mo_296087.main := OMA.S_mo_296087.w_main
