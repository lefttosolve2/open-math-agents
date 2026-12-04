import OMAStatements.S_arxiv_2307_16794

open PowerSeries OMA.S_arxiv_2307_16794

namespace OMA.X_arxiv_2307_16794

private lemma coeff_one_prod (f g : PowerSeries ℂ) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp

private lemma coeff_two_prod (f g : PowerSeries ℂ) :
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} by decide]
  simp
  ring

end OMA.X_arxiv_2307_16794

open OMA.X_arxiv_2307_16794

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_16794.main := by
  classical
  intro N _ t ht x
  let c := 1 - t⁻¹
  have hletter₀ (v : ℂ) : coeff 0 (virtualLetter t v) = 1 := by simp [virtualLetter]
  have hletter₁ (v : ℂ) : coeff 1 (virtualLetter t v) = c * v := by simp [virtualLetter, c]
  have hletter₂ (v : ℂ) : coeff 2 (virtualLetter t v) = -(t⁻¹ * c) * v ^ 2 := by
    simp [virtualLetter, c]
    ring
  have hzero (S : Finset (Fin N)) : coeff 0 (∏ i ∈ S, virtualLetter t (x i)) = 1 := by
    rw [coeff_zero_eq_constantCoeff, map_prod]
    apply Finset.prod_eq_one
    intro i _
    simpa only [coeff_zero_eq_constantCoeff] using hletter₀ (x i)
  have calculations (S : Finset (Fin N)) :
      coeff 1 (∏ i ∈ S, virtualLetter t (x i)) = c * (∑ i ∈ S, x i) ∧
      coeff 2 (∏ i ∈ S, virtualLetter t (x i)) =
        -(t⁻¹ * c) * (∑ i ∈ S, x i ^ 2) +
          c ^ 2 * ((∑ i ∈ S, x i) ^ 2 - ∑ i ∈ S, x i ^ 2) / 2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      obtain ⟨h₁, h₂⟩ := ih
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      constructor
      · rw [coeff_one_prod, hletter₀, hletter₁, hzero, h₁]
        ring
      · rw [coeff_two_prod, hletter₀, hletter₁, hletter₂, hzero, h₁, h₂]
        ring
  dsimp only
  obtain ⟨h₁, h₂⟩ := calculations Finset.univ
  constructor
  · rw [h₁]
    dsimp [c]
    field_simp [ht]
    ring
  · rw [h₂]
    dsimp [c]
    field_simp [ht]
    ring
