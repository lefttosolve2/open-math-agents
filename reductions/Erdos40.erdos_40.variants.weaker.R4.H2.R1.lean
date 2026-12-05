import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R4
import Mathlib

/-!
# Explicit Logarithmic Threshold & Representation-Sum Pigeonhole Reduction (`Erdos40.weaker.R4.H2.R1`)

We deepen `OMA.R_Erdos40_erdos_40_variants_weaker_R4.H2` (the weaker Erdős–Turán conjecture
with an arbitrary diverging factor `g(n) → ∞`) by fixing the explicit logarithmic factor
`g(n) = Nat.log 2 n + 1` and proving the global representation-sum double-counting identity:

1. **Logarithmic Divergence & Representation-Sum Pigeonhole (`H1`)**:
   - `g(n) = Nat.log 2 n + 1` satisfies `∀ n, 1 ≤ g n` and `∀ M, ∃ N, ∀ n ≥ N, M ≤ g n`;
   - **(Representation-Sum Double Counting)**: for every `A : Set ℕ` and `N : ℕ`,
     `((Finset.Icc 1 N).filter (· ∈ A)).card ^ 2 ≤ ∑ n ∈ Finset.range (2 * N + 1), ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card`;
   - **(Pigeonhole Maximum)**: consequently, for every `N : ℕ`, there exists `n ≤ 2 * N` with
     `((Finset.Icc 1 N).filter (· ∈ A)).card ^ 2 ≤ (2 * N + 1) * ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card`.
2. **Logarithmic-Factor Representation Core (`H2`)**: eliminates the existential choice of `g`
   and supplies the representation-sum pigeonhole bound directly to the remaining core.
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R4_H2_R1

open Finset
open scoped Classical

/-- Divergence of `Nat.log 2 n + 1`, representation-sum double counting, and its pigeonhole
maximum bound over `[0, 2 * N]`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ Nat.log 2 n + 1) ∧
  (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ Nat.log 2 n + 1) ∧
  (∀ (A : Set ℕ) (N : ℕ),
    ((Finset.Icc 1 N).filter (· ∈ A)).card ^ 2 ≤
      ∑ n ∈ Finset.range (2 * N + 1),
        ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card) ∧
  (∀ (A : Set ℕ) (N : ℕ), ∃ n ≤ 2 * N,
    ((Finset.Icc 1 N).filter (· ∈ A)).card ^ 2 ≤
      (2 * N + 1) * ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card)

/-- Core with fixed logarithmic growth factor `g(n) = Nat.log 2 n + 1`, equipped with the
representation-sum pigeonhole lower bound. -/
def H2 : Prop :=
  ∀ A : Set ℕ,
    (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N ≥ N₀,
      N ≤ (C * (Nat.log 2 N + 1) * ((Finset.Icc 1 N).filter (· ∈ A)).card) ^ 2) →
    (∀ N : ℕ, ∃ n ≤ 2 * N,
      ((Finset.Icc 1 N).filter (· ∈ A)).card ^ 2 ≤
        (2 * N + 1) * ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card) →
    ∀ K : ℕ, ∃ n : ℕ, K ≤ ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R4.H2 := by
  rintro ⟨hge1, hdiv, _, hpig⟩ h2
  refine ⟨fun n => Nat.log 2 n + 1, hge1, hdiv, ?_⟩
  intro A hdens K
  exact h2 A hdens (hpig A) K

end OMA.R_Erdos40_erdos_40_variants_weaker_R4_H2_R1
