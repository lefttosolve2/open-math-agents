import OMAStatements.S_arxiv_2307_16794
import Mathlib

theorem OMA.prodCoeffs {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → PowerSeries ℂ)
    (h0 : ∀ i, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.constantCoeff (∏ i ∈ s, f i) = 1 ∧
    PowerSeries.coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.coeff 1 (f i) ∧
    2 * PowerSeries.coeff 2 (∏ i ∈ s, f i) = 2 * ∑ i ∈ s, PowerSeries.coeff 2 (f i)
      + (∑ i ∈ s, PowerSeries.coeff 1 (f i)) ^ 2 - ∑ i ∈ s, PowerSeries.coeff 1 (f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    have hc1 : ∀ g h : PowerSeries ℂ, PowerSeries.coeff 1 (g * h) =
        PowerSeries.coeff 0 g * PowerSeries.coeff 1 h + PowerSeries.coeff 1 g * PowerSeries.coeff 0 h := by
      intro g h
      rw [PowerSeries.coeff_mul]
      simp [Finset.Nat.antidiagonal_succ]
      try ring
    have hc2 : ∀ g h : PowerSeries ℂ, PowerSeries.coeff 2 (g * h) =
        PowerSeries.coeff 0 g * PowerSeries.coeff 2 h + PowerSeries.coeff 1 g * PowerSeries.coeff 1 h
        + PowerSeries.coeff 2 g * PowerSeries.coeff 0 h := by
      intro g h
      rw [PowerSeries.coeff_mul]
      simp [Finset.Nat.antidiagonal_succ]
      try ring
    have e0 : ∀ g : PowerSeries ℂ, PowerSeries.coeff 0 g = PowerSeries.constantCoeff g := by
      intro g; simp
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨?_, ?_, ?_⟩
    · simp [map_mul, h0 a, ih0]
    · rw [hc1, e0, e0, h0 a, ih0, ih1]; ring
    · rw [hc2, e0, e0, h0 a, ih0, ih1]
      linear_combination ih2

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_16794.main := by
  intro N _ t ht x
  intro e p₁ p₂
  have h0 : ∀ i, PowerSeries.constantCoeff (OMA.S_arxiv_2307_16794.virtualLetter t (x i)) = 1 := by
    intro i
    simp [OMA.S_arxiv_2307_16794.virtualLetter, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  obtain ⟨_, h1, h2⟩ := OMA.prodCoeffs Finset.univ _ h0
  have c1 : ∀ i, PowerSeries.coeff 1 (OMA.S_arxiv_2307_16794.virtualLetter t (x i)) = (1 - t⁻¹) * x i := by
    intro i; simp [OMA.S_arxiv_2307_16794.virtualLetter, PowerSeries.coeff_mk]
  have c2 : ∀ i, PowerSeries.coeff 2 (OMA.S_arxiv_2307_16794.virtualLetter t (x i)) = (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) := by
    intro i; simp [OMA.S_arxiv_2307_16794.virtualLetter, PowerSeries.coeff_mk]
  simp only [c1, c2] at h1 h2
  have s1 : ∑ i, (1 - t⁻¹) * x i = (1 - t⁻¹) * p₁ := by simp [p₁, Finset.mul_sum]
  have s2 : ∑ i, (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) = -(1 - t⁻¹) * t⁻¹ * p₂ := by
    simp only [p₂, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have s3 : ∑ i, ((1 - t⁻¹) * x i) ^ 2 = (1 - t⁻¹) ^ 2 * p₂ := by
    simp only [p₂, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [s1] at h1
  rw [s1, s2, s3] at h2
  have key : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  constructor
  · rw [h1]; linear_combination p₁ * key
  · have : PowerSeries.coeff 2 e = (2 * (-(1 - t⁻¹) * t⁻¹ * p₂) + ((1 - t⁻¹) * p₁) ^ 2 - (1 - t⁻¹) ^ 2 * p₂) / 2 := by
      rw [← h2]; ring
    rw [this]
    field_simp
    ring
