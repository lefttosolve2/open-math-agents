import OMAReductions.R_Singmaster_singmaster_R1

-- Reduction Singmaster.singmaster.R1.H3.R1 of step Singmaster.singmaster.R1.H3
-- Credit: @Oceanswave

/-!
# Polynomial-in-Log Edge-Region Reduction of Singmaster's Conjecture (`Singmaster`)

Eliminates `Real.exp`, `Real.rpow ((3 : ℝ) / 4)`, and the negated conjunction from the open edge
step `OMA.R_Singmaster_singmaster_R1.H3`, showing that for `(n, k) ∈ Singmaster.solutions t` the
edge condition `¬ (exp ((log n)^(3/4)) ≤ k ∧ k + exp ((log n)^(3/4)) ≤ n)` is identical to
`Real.log k ^ 4 < Real.log n ^ 3 ∨ Real.log (n - k) ^ 4 < Real.log n ^ 3`.
-/

namespace OMA.R_Singmaster_singmaster_R1_H3_R1

def H1 : Prop :=
  (∃ C : ℕ, ∀ t : ℕ, 1 < t →
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧
      (Real.log (p.2 : ℝ) ^ 4 < Real.log (p.1 : ℝ) ^ 3 ∨
        Real.log ((p.1 - p.2 : ℕ) : ℝ) ^ 4 < Real.log (p.1 : ℝ) ^ 3)}.ncard ≤ C) →
  (∃ C : ℕ, ∀ t : ℕ, 1 < t →
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧
      ¬ (Real.exp (Real.log (p.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (p.2 : ℝ) ∧
      (p.2 : ℝ) + Real.exp (Real.log (p.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (p.1 : ℝ))}.ncard ≤ C)

def H2 : Prop :=
  ∃ C : ℕ, ∀ t : ℕ, 1 < t →
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧
      (Real.log (p.2 : ℝ) ^ 4 < Real.log (p.1 : ℝ) ^ 3 ∨
        Real.log ((p.1 - p.2 : ℕ) : ℝ) ^ 4 < Real.log (p.1 : ℝ) ^ 3)}.ncard ≤ C

theorem main : H1 → H2 → OMA.R_Singmaster_singmaster_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Singmaster_singmaster_R1_H3_R1
