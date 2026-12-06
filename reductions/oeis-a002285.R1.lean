import OMAStatements.S_oeis_a002285

-- Reduction oeis-a002285.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a002285_R1

open OMA.S_oeis_a002285

def H1 : Prop := Tendsto (fun n : ℕ => ((Nat.digits 10 (H (10 ^ n)).num.natAbs).length : ℝ) / 10 ^ ((n : ℝ) - 1))
      atTop (𝓝 (Real.logb 10 (Real.exp 1)))

def H2 : Prop := Tendsto (fun n : ℕ => ((Nat.digits 10 (H (10 ^ n)).den).length : ℝ) / 10 ^ ((n : ℝ) - 1))
      atTop (𝓝 (Real.logb 10 (Real.exp 1)))

def H3 : Prop := ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun n : ℕ => (Nat.log k (H (k ^ n)).num.natAbs : ℝ) / (k : ℝ) ^ ((n : ℝ) - 1))
        atTop (𝓝 (Real.logb k (Real.exp 1)))

def H4 : Prop := Tendsto (fun n : ℕ => (Nat.log k (H (k ^ n)).den : ℝ) / (k : ℝ) ^ ((n : ℝ) - 1))
        atTop (𝓝 (Real.logb k (Real.exp 1)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a002285.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a002285_R1
