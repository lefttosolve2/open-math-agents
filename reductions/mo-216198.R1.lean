import OMAStatements.S_mo_216198

-- Reduction mo-216198.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_216198_R1

open OMA.S_mo_216198

def H1 : Prop := (∀ (k t : ℕ), 2 ≤ k → t < 2 ^ (k - 1) →
      ∀ (r : ℕ → ℕ) (u : ℝ),
        let p : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k - 1)
        Tendsto (fun m : ℕ =>
          ((r m : ℝ) - p * (m : ℝ)) / Real.sqrt (p * (1 - p) * (m : ℝ)))
          atTop (𝓝 u) →
        Tendsto (fun X : ℕ =>
          density X fun n => classCount n k t ≤ r (primeCount n))
          atTop (𝓝 (gaussianCDF u)))

def H2 : Prop := (∀ (k t : ℕ), 2 ≤ k → t < 2 ^ (k - 1) →
      ∀ β : ℝ, 0 < β →
        Tendsto (fun X : ℕ =>
          density X fun n =>
            (classCount n k t : ℝ) ≤ (primeCount n : ℝ) ^ β)
          atTop (𝓝 (if β < 1 then 0 else 1)))

def H3 : Prop := (∀ n : ℕ, classCount n 1 0 =
      primeCount n - (if 2 ∈ n.primeFactors then 1 else 0))

def H4 : Prop := Tendsto (fun X : ℕ =>
      density X (fun n => classCount n 2 0 = 0) * Real.sqrt (Real.log X))
      atTop (𝓝 zeroCutoffConstant)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_216198.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_216198_R1
