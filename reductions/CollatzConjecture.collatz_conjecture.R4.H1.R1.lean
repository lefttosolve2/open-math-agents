import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4

-- Reduction CollatzConjecture.collatz_conjecture.R4.H1.R1 of step CollatzConjecture.collatz_conjecture.R4.H1

/-!
# Natural-density-zero reduction for logarithmic sub-square-root Collatz contraction

Reduces `CollatzConjecture.collatz_conjecture.R4.H1` (logarithmic density zero of integers `n ≥ 2`
whose Collatz orbit never drops below `√n`) to natural density zero of the same exceptional set,
factoring out the classical analytic-number-theory implication (natural density `0` implies
logarithmic density `0`, proved via dyadic blocking and Cauchy condensation of the harmonic series).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R1

open CollatzConjecture

/-- Natural density zero implies logarithmic density zero: if `P : ℕ → Prop` has natural density `0`
on `[2, X)`, then its harmonic weight `∑_{2 ≤ n < X, P n} 1/n` is `o(∑_{1 ≤ n < X} 1/n)`. -/
def H1 : Prop :=
  ∀ (P : ℕ → Prop) [DecidablePred P],
    (∀ m : ℕ, 0 < m → ∃ N₀ : ℕ, ∀ X : ℕ, N₀ ≤ X →
      m * ((Finset.Ico 2 X).filter P).card ≤ X) →
    ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (d : ℚ) * ∑ n ∈ (Finset.Ico 2 X).filter P, (1 : ℚ) / n <
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

/-- Natural density zero of the Collatz `√n`-exceptional set: the count of `2 ≤ n < X` whose
Collatz orbit never drops strictly below `√n` is `o(X)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ N₀ : ℕ, ∀ X : ℕ, N₀ ≤ X →
    m * Nat.card {n : ℕ // 2 ≤ n ∧ n < X ∧ ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2} ≤ X

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4.H1 := by
  classical
  intro hnat hdens d hd
  let P : ℕ → Prop := fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2
  have hP : ∀ m : ℕ, 0 < m → ∃ N₀ : ℕ, ∀ X : ℕ, N₀ ≤ X →
      m * ((Finset.Ico 2 X).filter P).card ≤ X := by
    intro m hm
    obtain ⟨N₀, hN₀⟩ := hdens m hm
    refine ⟨N₀, fun X hX => ?_⟩
    have hcard : ((Finset.Ico 2 X).filter P).card =
        Nat.card {n : ℕ // 2 ≤ n ∧ n < X ∧ P n} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun n => by
        simp only [Finset.mem_filter, Finset.mem_Ico, and_assoc])
    rw [hcard]
    exact hN₀ X hX
  obtain ⟨N, hN⟩ := hnat P hP d hd
  refine ⟨N, fun X hX => ?_⟩
  convert hN X hX

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R1
