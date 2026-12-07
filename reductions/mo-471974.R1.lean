import OMAStatements.S_mo_471974

-- Reduction mo-471974.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_471974_R1

open OMA.S_mo_471974

def H1 : Prop := ∀ (δ lam : ℝ), 0 < δ → δ ≤ 1 → 0 < lam →
      (∀ (p : ℕ → ℝ), IsProbDist p →
        IsProbDist (step δ lam p) ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          pgf (step δ lam p) s =
            Real.exp (-lam * (1 - s)) *
              (p 0 + (pgf p (δ + (1 - δ) * s) - p 0) / (δ + (1 - δ) * s)))

def H2 : Prop := ∀ (δ lam : ℝ), (∀ (p : ℕ → ℝ), IsProbDist p → HasFiniteMean p →
        HasFiniteMean (step δ lam p) ∧
        expectation (step δ lam p) = (1 - δ) * (expectation p - (1 - p 0)) + lam)

def H3 : Prop := ∀ (δ lam : ℝ), (∀ (p q : ℕ → ℝ), IsProbDist p → HasFiniteMean p → IsProbDist q → HasFiniteMean q →
        w1Dist (step δ lam p) (step δ lam q) ≤ (1 - δ) * w1Dist p q)

def H4 : Prop := ∀ (δ lam : ℝ), (∀ t : ℕ,
        IsProbDist ((step δ lam)^[t] dirac0) ∧
        HasFiniteMean ((step δ lam)^[t] dirac0) ∧
        expectation ((step δ lam)^[t] dirac0) ≤ (lam / δ) * (1 - (1 - δ) ^ t)) ∧ (∃! π : ℕ → ℝ, IsProbDist π ∧ step δ lam π = π) ∧ (∀ (π : ℕ → ℝ), IsProbDist π → step δ lam π = π →
        HasFiniteMean π ∧
        (∀ t : ℕ,
          w1Dist ((step δ lam)^[t] dirac0) π ≤ (lam / δ) * (1 - δ) ^ t ∧
          ∑' k : ℕ, |((step δ lam)^[t] dirac0) k - π k| ≤ 2 * (lam / δ) * (1 - δ) ^ t ∧
          |expectation ((step δ lam)^[t] dirac0) - expectation π| ≤ (lam / δ) * (1 - δ) ^ t) ∧
        (∀ k : ℕ, Filter.Tendsto (fun t : ℕ => ((step δ lam)^[t] dirac0) k)
          Filter.atTop (nhds (π k))) ∧
        Filter.Tendsto (fun t : ℕ => expectation ((step δ lam)^[t] dirac0))
          Filter.atTop (nhds (expectation π)) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          pgf π s =
            Real.exp (-lam * (1 - s)) *
              (π 0 + (pgf π (δ + (1 - δ) * s) - π 0) / (δ + (1 - δ) * s))) ∧
        expectation π = (lam - (1 - δ) * (1 - π 0)) / δ ∧
        (lam - (1 - δ)) / δ ≤ expectation π ∧
        expectation π ≤ lam / δ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_471974.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_471974_R1
