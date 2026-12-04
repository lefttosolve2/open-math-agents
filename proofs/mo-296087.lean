import OMAStatements.S_mo_296087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hint hsum heq
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : ∫ ω, ∑ i, w i ω ∂μ = 1 := by
    rw [MeasureTheory.integral_congr_ae hsum]
    simp
  have h2 : ∫ ω, ∑ i, w i ω ∂μ = ∑ i, ∫ ω, w i ω ∂μ :=
    MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hint i)
  have hc : ∀ i, ∫ ω, w i ω ∂μ = ∫ ω, w ⟨0, hn⟩ ω ∂μ := fun i => heq i ⟨0, hn⟩
  have h3 : (n : ℝ) * ∫ ω, w ⟨0, hn⟩ ω ∂μ = 1 := by
    rw [← h1, h2, Finset.sum_congr rfl (fun i _ => hc i)]
    simp
  have h4 : ∫ ω, ∑ i, p i * w i ω ∂μ = ∑ i, p i * ∫ ω, w i ω ∂μ := by
    rw [MeasureTheory.integral_finset_sum Finset.univ
      (fun i _ => (hint i).const_mul (p i))]
    exact Finset.sum_congr rfl (fun i _ => MeasureTheory.integral_const_mul _ _)
  have h5 : ∑ i, p i * ∫ ω, w i ω ∂μ = (∑ i, p i) * ∫ ω, w ⟨0, hn⟩ ω ∂μ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [hc i])
  rw [h4, h5, eq_div_iff hn']
  linear_combination (∑ i, p i) * h3
