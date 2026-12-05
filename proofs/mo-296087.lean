import OMAStatements.S_mo_296087

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hint hsum heq
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set m := ∫ ω, w ⟨0, hn⟩ ω ∂μ with hm
  have hall : ∀ i, (∫ ω, w i ω ∂μ) = m := fun i => heq i _
  have hone : (∫ ω, ∑ i, w i ω ∂μ) = 1 := by
    rw [integral_congr_ae (g := fun _ => (1:ℝ)) hsum]
    simp
  rw [integral_finset_sum _ (fun i _ => hint i)] at hone
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hone
  rw [integral_finset_sum _ (fun i _ => (hint i).const_mul (p i))]
  simp only [integral_const_mul, hall]
  rw [← Finset.sum_mul]
  field_simp
  linear_combination (∑ i, p i) * hone
