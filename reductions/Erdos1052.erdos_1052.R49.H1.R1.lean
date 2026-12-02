import OMAReductions.R_Erdos1052_erdos_1052_R49
import Mathlib

-- Reduction Erdos1052.erdos_1052.R49.H1.R1 of step Erdos1052.erdos_1052.R49.H1
-- Credit: @LiJiaHua1024

/-!
Splits Graham's classification of unitary perfect numbers with squarefree odd part
by the `2`-adic valuation `n.factorization 2`:
- `H1`: upper bound `n.factorization 2 <= 6` (gap theorem ceiling);
- `H2`: low-valuation classification `n.factorization 2 <= 2` forces `n = 6` or `n = 60`;
- `H3`: bounded high-valuation classification `3 <= n.factorization 2 <= 6` forces `n = 87360`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R49_H1_R1

/-- Gap-theorem `2`-adic valuation ceiling: any unitary perfect number with squarefree odd part
has `n.factorization 2 <= 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.«Prime» → p ≠ 2 → ¬ p ^ 2 ∣ n) →
    n.factorization 2 ≤ 6

/-- Low `2`-adic valuation classification: any unitary perfect number with squarefree odd part
and `n.factorization 2 <= 2` is either `6` or `60`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.«Prime» → p ≠ 2 → ¬ p ^ 2 ∣ n) →
    n.factorization 2 ≤ 2 →
    n = 6 ∨ n = 60

/-- Bounded high `2`-adic valuation classification: any unitary perfect number with squarefree
odd part and `3 <= n.factorization 2 <= 6` equals `87360`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.«Prime» → p ≠ 2 → ¬ p ^ 2 ∣ n) →
    3 ≤ n.factorization 2 → n.factorization 2 ≤ 6 →
    n = 87360

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R49.H1 := by
  intro h1 h2 h3 n hn hsq
  have hle6 : n.factorization 2 ≤ 6 := h1 n hn hsq
  by_cases hle2 : n.factorization 2 ≤ 2
  · rcases h2 n hn hsq hle2 with h6 | h60
    · exact Or.inl h6
    · exact Or.inr (Or.inl h60)
  · have hge3 : 3 ≤ n.factorization 2 := by omega
    exact Or.inr (Or.inr (h3 n hn hsq hge3 hle6))

end OMA.R_Erdos1052_erdos_1052_R49_H1_R1
