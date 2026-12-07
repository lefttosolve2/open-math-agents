import OMAStatements.S_mo_407222

-- Reduction mo-407222.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_407222_R1

open OMA.S_mo_407222

def H1 : Prop := (∀ (T : PlaneTiling) (cells : Finset T.Cell), cells.Nonempty → ∀ k : ℕ, 0 < k →
      ∀ s : Sampling, meanOverColors s (T.onCells cells) k =
        edgeAverage (T.onCells cells) k (meanInGraph s))

def H2 : Prop := (∀ (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell),
      rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r)

def H3 : Prop := (∀ T : PlaneTiling, RequestedTiling T → ∀ k : ℕ, 0 < k → ∀ s : Sampling,
      HasMean T s k (spatialAnswer T s k))

def H4 : Prop := ¬ DeterminedByCorners .cluster ∧ ¬ DeterminedByCorners .cell

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_407222.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_407222_R1
