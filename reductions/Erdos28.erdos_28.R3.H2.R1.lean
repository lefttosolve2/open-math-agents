import OMAReductions.R_Erdos28_erdos_28_R3
import Mathlib

/-!
# Threshold Elimination & Square-Root Basis Density Lower Bound (`Erdos28.R3.H2.R1`)

We deepen `OMA.R_Erdos28_erdos_28_R3.H2` (the integer unbounded-representation core of the
`$500` Erdős–Turán conjecture on additive bases) by:

1. **Trivial Upper Bound `sumRep A n ≤ n + 1` & Square-Root Basis Density (`H1`)**:
   - **(Representation Ceiling)**: for every `A : Set ℕ` and `n : ℕ`, `sumRep A n ≤ n + 1`,
     which eliminates the threshold parameter `N₀` completely (replacing `M` by `max M (N₀ + 1)`
     forces any witness `n` with `max M (N₀ + 1) ≤ sumRep A n` to satisfy `N₀ ≤ n`);
   - **(Asymptotic Basis Density Lower Bound)**: for every asymptotic basis `A : Set ℕ` with
     `(A + A)ᶜ.Finite`, there exists `K : ℕ` such that for all `N ≥ K`,
     `N - K ≤ ((Finset.Icc 0 N).filter (· ∈ A)).card ^ 2`.
2. **Threshold-Free Basis-Density Core (`H2`)**: removes `N₀` entirely and supplies the exact
   square-root counting lower bound `N - K ≤ |A ∩ [0, N]|^2` to the remaining Erdős–Turán core.
-/

namespace OMA.R_Erdos28_erdos_28_R3_H2_R1

open Set Finset AdditiveCombinatorics
open scoped Pointwise Classical

/-- Trivial upper bound `sumRep A n ≤ n + 1` and the square-root density lower bound for every
asymptotic additive basis of order `2`. -/
def H1 : Prop :=
  (∀ (A : Set ℕ) (n : ℕ), sumRep A n ≤ n + 1) ∧
  (∀ A : Set ℕ, (A + A)ᶜ.Finite →
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → N - K ≤ ((Finset.Icc 0 N).filter (· ∈ A)).card ^ 2)

/-- Threshold-free (`N₀`-eliminated) Erdős–Turán core equipped with the asymptotic basis density
lower bound `N - K ≤ |A ∩ [0, N]|^2`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, (A + A)ᶜ.Finite →
    (∃ K : ℕ, ∀ N : ℕ, K ≤ N → N - K ≤ ((Finset.Icc 0 N).filter (· ∈ A)).card ^ 2) →
    ∀ M : ℕ, ∃ n : ℕ, M ≤ sumRep A n

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R3.H2 := by
  rintro ⟨hceil, hdens⟩ h2 A hfin M N₀
  obtain ⟨n, hn⟩ := h2 A hfin (hdens A hfin) (max M (N₀ + 1))
  have h1 : M ≤ sumRep A n := (le_max_left M (N₀ + 1)).trans hn
  have h2' : N₀ + 1 ≤ sumRep A n := (le_max_right M (N₀ + 1)).trans hn
  have h3 : sumRep A n ≤ n + 1 := hceil A n
  exact ⟨n, by omega, h1⟩

end OMA.R_Erdos28_erdos_28_R3_H2_R1
