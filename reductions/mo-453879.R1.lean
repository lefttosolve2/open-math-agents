import OMAStatements.S_mo_453879

-- Reduction mo-453879.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_453879_R1

open OMA.S_mo_453879

def H1 : Prop := (∀ (d n m : ℕ) (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
      (K : Set (Euclidean d)) (ε p : ℝ) (center : Fin m → Euclidean d),
      0 < n → K.Nonempty → IsCompact K → μ K = 1 → 0 < ε → 0 < p → p ≤ 1 →
      (∀ x ∈ K, ∃ i, dist x (center i) < ε / 2) →
      (∀ i, p ≤ μ.real (Metric.ball (center i) (ε / 2))) →
      failureProbability μ n K ε ≤ m * (1 - p) ^ n)

def H2 : Prop := (∀ (d n q : ℕ) (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
      (K : Set (Euclidean d)) (ε c : ℝ),
      0 < n → K.Nonempty → IsCompact K → μ K = 1 → 0 < ε → 0 < c →
      (∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ ε / 2 → c * r ^ q ≤ μ.real (Metric.ball x r)) →
      failureProbability μ n K ε ≤
        Real.exp (-((n : ℝ) * c * (ε / 2) ^ q)) / (c * (ε / 4) ^ q))

def H3 : Prop := (∀ (d k : ℕ) (K S : Set (Euclidean d)) (ε a b : ℝ),
      K.Nonempty → S.Nonempty → IsCompact K → IsCompact S → 0 ≤ ε →
      Metric.hausdorffDist K S ≤ ε → a + 2 * ε ≤ b →
      persistentRank k K (a - ε) (b + ε) ≤ persistentRank k S a b ∧
      persistentRank k S a b ≤ persistentRank k K (a + ε) (b - ε))

def H4 : Prop := (let K := Metric.sphere (0 : Euclidean 2) 1
     persistentRank 1 K (1 / 4) (1 / 2) = 1 ∧
       ∀ (n : ℕ) (α : ℝ), 0 < n → 0 < α → α < 1 →
         ∃ μ : Measure (Euclidean 2), IsProbabilityMeasure μ ∧ μ.support = K ∧
           (∀ y : Euclidean 2, μ {y} = 0) ∧
           1 - α < (sampleLaw μ n).real
             {x | persistentRank 1 (Set.range x) (1 / 4) (1 / 2) = 0})

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_453879.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_453879_R1
