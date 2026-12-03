import OMAStatements.S_mo_296087
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hw hsum heq
  have hint : ∀ i, (∫ ω, p i * w i ω ∂μ) = p i * ∫ ω, w i ω ∂μ := fun i => MeasureTheory.integral_const_mul _ _
  rw [MeasureTheory.integral_finset_sum _ (fun i _ => (hw i).const_mul (p i))]
  have h2 : (fun ω => ∑ i, w i ω) =ᵐ[μ] (fun _ => (1 : ℝ)) := hsum
  have h1 : ∑ i, (∫ ω, w i ω ∂μ) = 1 := by
    rw [← MeasureTheory.integral_finset_sum _ (fun i _ => hw i), MeasureTheory.integral_congr_ae h2]
    simp
  have he : ∀ i, (∫ ω, w i ω ∂μ) = ∫ ω, w ⟨0, hn⟩ ω ∂μ := fun i => heq i _
  simp only [hint, he] at h1 ⊢
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hv : (∫ ω, w ⟨0, hn⟩ ω ∂μ) = 1 / n := by field_simp; linarith
  rw [← Finset.sum_mul, hv]
  ring
