import OMAStatements.S_mo_243687

-- Reduction mo-243687.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_243687_R1

open OMA.S_mo_243687

def H1 : Prop := -- (1) Invertible linear bijection stdSimplex (n + 1) ≃ orderedWeightedSimplex a and range of x₁
    (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) →
      (∀ z, invSampleMap a (sampleMap a z) = z) ∧
      (∀ x, sampleMap a (invSampleMap a x) = x) ∧
      Set.BijOn (sampleMap a) (stdSimplex (n + 1)) (orderedWeightedSimplex a) ∧
      (∀ z ∈ stdSimplex (n + 1),
        (partialWeightSum a (Fin.last n))⁻¹ ≤ sampleMap a z 0 ∧
        sampleMap a z 0 ≤ (partialWeightSum a 0)⁻¹) ∧
      (∃ z ∈ stdSimplex (n + 1), sampleMap a z 0 = (partialWeightSum a (Fin.last n))⁻¹) ∧
      (∃ z ∈ stdSimplex (n + 1), sampleMap a z 0 = (partialWeightSum a 0)⁻¹))

def H2 : Prop := -- (2a) General Ali / divided-difference tail formula for distinct-weighted sums on Δ_n
    (∀ (n : ℕ), 1 ≤ n → ∀ (c : Fin (n + 1) → ℝ), Function.Injective c → ∀ (t : ℝ),
      (n.factorial : ℝ) *
          (MeasureTheory.volume
            (euclidSimplex n ∩ {u : Fin n → ℝ | t < simplexLinear c u})).toReal =
        ∑ k : Fin (n + 1),
          (max (c k - t) 0) ^ n / ∏ j ∈ Finset.univ.erase k, (c k - c j))

def H3 : Prop := -- (2b) Exact CDF of x₁ on the ordered weighted simplex X a
    (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) → ∀ (t : ℝ),
      (MeasureTheory.volume
          (euclidSimplex n ∩
            {u : Fin n → ℝ |
              simplexLinear (fun k => (partialWeightSum a k)⁻¹) u ≤ t})).toReal /
          (MeasureTheory.volume (euclidSimplex n)).toReal =
        1 - ∑ k : Fin (n + 1),
          (max ((partialWeightSum a k)⁻¹ - t) 0) ^ n /
            ∏ j ∈ Finset.univ.erase k,
              ((partialWeightSum a k)⁻¹ - (partialWeightSum a j)⁻¹))

def H4 : Prop := -- (3) Exact volume of Δ_n and exact uniform mean of x₁
    ((∀ n : ℕ, (MeasureTheory.volume (euclidSimplex n)).toReal = 1 / (n.factorial : ℝ)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) →
        (n.factorial : ℝ) *
            ∫ u in euclidSimplex n,
              simplexLinear (fun k => (partialWeightSum a k)⁻¹) u =
          (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), (partialWeightSum a k)⁻¹))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_243687.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_243687_R1
