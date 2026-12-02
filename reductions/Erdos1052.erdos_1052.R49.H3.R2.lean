import OMAReductions.R_Erdos1052_erdos_1052_R49
import Mathlib

-- Reduction Erdos1052.erdos_1052.R49.H3.R2 of step Erdos1052.erdos_1052.R49.H3
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos1052_erdos_1052_R49.H3` (finiteness of unitary perfect numbers with at least
two distinct repeated odd primes) into the three `3`-adic divisibility regimes:
- `H1`: `3`-free regime (`not 3 | n`), where both repeated odd primes are at least `5`.
- `H2`: simple-ternary regime (`3 | n` and `not 9 | n`), where `v_3(n) = 1`.
- `H3`: repeated-ternary regime (`9 | n`), where `3` itself is a repeated odd prime factor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R49_H3_R2

/-- `3`-free regime (`not 3 | n`) with at least two distinct repeated odd primes. -/
def H1 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ¬ 3 ∣ n ∧
    ∃ p q : ℕ, p.«Prime» ∧ q.«Prime» ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n}.Finite

/-- Simple-ternary regime (`3 | n` and `not 9 | n`) with at least two distinct repeated odd primes. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧ ¬ 9 ∣ n ∧
    ∃ p q : ℕ, p.«Prime» ∧ q.«Prime» ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n}.Finite

/-- Repeated-ternary regime (`9 | n`) with at least two distinct repeated odd primes. -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 9 ∣ n ∧
    ∃ p q : ℕ, p.«Prime» ∧ q.«Prime» ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R49.H3 := by
  intro h1 h2 h3
  dsimp only [H1, H2, H3, OMA.R_Erdos1052_erdos_1052_R49.H3] at h1 h2 h3 ⊢
  refine (h1.union (h2.union h3)).subset ?_
  intro n hn
  by_cases h3d : 3 ∣ n
  · by_cases h9d : 9 ∣ n
    · exact Or.inr (Or.inr ⟨hn.1, h9d, hn.2⟩)
    · exact Or.inr (Or.inl ⟨hn.1, h3d, h9d, hn.2⟩)
  · exact Or.inl ⟨hn.1, h3d, hn.2⟩

end OMA.R_Erdos1052_erdos_1052_R49_H3_R2
