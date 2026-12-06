import OMAStatements.S_mo_499047

-- Reduction mo-499047.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_499047_R1

open OMA.S_mo_499047

def H1 : Prop := ∀ (Ω V : Type*) [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]
      (μ : Measure Ω) [IsFiniteMeasure μ] (path : Ω → ℕ → V)
      (_hm : ∀ n, Measurable (fun ω => path ω n)) (T : Ω → ℕ) (_hT : Measurable T)
      (C : ℝ), 0 ≤ C →
      (∀ i j, eventProb μ (fun ω => path ω i = path ω j) ≤ C / (↑(i.dist j) + 1)) →
      (∀ N, collisionExpectation μ path N ≤ 2 * C * (N : ℝ) * (1 + Real.log N))

def H2 : Prop := ∀ (Ω V : Type*) [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]
      (μ : Measure Ω) [IsFiniteMeasure μ] (path : Ω → ℕ → V)
      (_hm : ∀ n, Measurable (fun ω => path ω n)) (T : Ω → ℕ) (_hT : Measurable T)
      (C : ℝ), (∀ N, 0 < N → ∀ r, r ≤ N →
        timeTail μ T N - collisionError C r N ≤
          eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) ∧
        eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) ≤ timeTail μ T r ∧
        eventProb μ (fun ω => rangeSize (path ω) (T ω) = r) ≤
          timeTail μ T r - timeTail μ T N + collisionError C r N)

def H3 : Prop := ∀ (Ω V : Type*) [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]
      (μ : Measure Ω) [IsFiniteMeasure μ] (path : Ω → ℕ → V)
      (_hm : ∀ n, Measurable (fun ω => path ω n)) (T : Ω → ℕ) (_hT : Measurable T)
      (C : ℝ), ∀ A E : ℝ, 0 ≤ A → 0 ≤ E →
        (∀ r : ℕ, 1 ≤ Real.log r →
          (∀ n : ℕ, r ≤ n → |timeTail μ T n - A / Real.log n| ≤ E / (Real.log n) ^ 2) →
          let L := Real.log r
          |eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) - A / L| ≤
            A * (1 + 3 * Real.log L) / L ^ 2 + (E + 12 * C) / L ^ 2 ∧
          eventProb μ (fun ω => rangeSize (path ω) (T ω) = r) ≤
            A * (1 + 3 * Real.log L) / L ^ 2 + (2 * E + 12 * C) / L ^ 2)

def H4 : Prop := ∀ (Ω V : Type*) [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]
      (μ : Measure Ω) [IsFiniteMeasure μ] (path : Ω → ℕ → V)
      (_hm : ∀ n, Measurable (fun ω => path ω n)) (T : Ω → ℕ) (_hT : Measurable T)
      (C : ℝ), ((∀ᶠ n : ℕ in atTop, |timeTail μ T n - A / Real.log n| ≤ E / (Real.log n) ^ 2) →
          Tendsto (fun r : ℕ => Real.log r * eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)))
            atTop (𝓝 A)) ∧ ((∀ᵐ ω ∂μ, 0 < T ω) → ∀ r : ℕ, 1 ≤ Real.log (r + 1 : ℕ) →
          (∀ n : ℕ, r + 1 ≤ n → |timeTail μ T n - A / Real.log n| ≤ E / (Real.log n) ^ 2) →
          let L := Real.log (r + 1 : ℕ)
          eventProb μ (fun ω => rangeSize (path ω) (T ω) - 1 = r) ≤
            A * (1 + 3 * Real.log L) / L ^ 2 + (2 * E + 12 * C) / L ^ 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_499047.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_499047_R1
