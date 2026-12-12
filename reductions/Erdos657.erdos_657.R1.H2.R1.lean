import OMAReductions.R_Erdos657_erdos_657_R1
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Reduction Erdos657.erdos_657.R1.H2.R1 of step Erdos657.erdos_657.R1.H2

/-
# Heavy-Isometry Scarcity and Bounded-Defect Consistent Chart Reduction for Erdős Problem 657

The parent step `OMA.R_Erdos657_erdos_657_R1.H2` asks whether for every integer multiplier `M`,
every sufficiently large `n`-point isosceles-free planar set `A ⊆ ℝ²` satisfies
`M * n ≤ distinctDistances A`.

We decompose `OMA.R_Erdos657_erdos_657_R1.H2` into three clean components:
1. `H1` (**Combinatorial-Geometric Coding-to-Distances Growth Theorem**): Whenever an `n`-point
   isosceles-free planar set `A ⊆ ℝ²` satisfies `H`-heavy-isometry scarcity (at most `n / H`
   planar isometries map at least `n / H` points of `A` back into `A`, at the Ramsey-triangle
   threshold `H = 4 * (2 * K * k * (m * (M + 1) + e)) ^ 3 + 1`, `K = 16 ^ k * (k!) ^ 3`) and
   admits a `k`-chart row-injective consistent coding cover with per-distance menu size at most `m`,
   at most `e * n` exceptional distance-code pairs, and at most `b * n` uncovered pairs, one has
   `M * n ≤ distinctDistances A`.
2. `H2` (**Planar Heavy-Isometry Scarcity for Isosceles-Free Sets**): For every fixed `H ≥ 1`,
   every sufficiently large `n`-point isosceles-free set `A ⊆ ℝ²` has at most `n / H` planar
   isometries `f : ℝ² ≃ᵢ ℝ²` satisfying `n ≤ H * (A.filter fun x => f x ∈ A).card`.
3. `H3` (**Inverse Bounded-Defect Chart Cover under Linearly Few Distances**): For every `M`, there
   exist parameters `(k, m, e, b, N)` such that every `n`-point isosceles-free set `A ⊆ ℝ²` (`n ≥ N`)
   with `distinctDistances A < M * n` admits a `(k, m, e, b)` consistent row-injective coding cover.
-/

namespace OMA.R_Erdos657_erdos_657_R1_H2_R1

open Finset
open scoped EuclideanGeometry BigOperators Classical

/-- Combinatorial-geometric coding-to-distances growth theorem: heavy-isometry scarcity together
with a bounded-defect consistent `k`-chart distance-menu cover forces `M * n ≤ distinctDistances A`. -/
def H1 : Prop :=
  ∀ M k m e b n : ℕ,
    let K := 16 ^ k * Nat.factorial k ^ 3
    let H := 4 * (2 * K * k * (m * (M + 1) + e)) ^ 3 + 1
    H ≤ n → 2 * K * b < n →
    ∀ A : Finset ℝ², A.card = n → (A : Set ℝ²).IsIsoscelesFree →
      (∀ R : Finset (ℝ² ≃ᵢ ℝ²),
        (∀ f ∈ R, n ≤ H * (A.filter fun x => f x ∈ A).card) → H * R.card ≤ n) →
      (∃ (c : Fin k → ℝ² → ℝ² → ℕ) (op : Fin k → ℕ → ℕ → ℕ)
         (W : Fin k → ℝ → Finset ℕ) (E : Fin k → Finset (ℝ × ℕ))
         (B : Finset (ℝ² × ℝ²)),
        (∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, c i x y = c i x z → y = z) ∧
        (∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, c i y z = op i (c i x y) (c i x z)) ∧
        (∀ i l, (W i l).card ≤ m) ∧
        (∑ i : Fin k, (E i).card) ≤ e * n ∧
        B.card ≤ b * n ∧
        (∀ x ∈ A, ∀ y ∈ A, (x, y) ∈ B ∨
          ∃ i : Fin k, c i x y ∈ W i (dist x y) ∨ (dist x y, c i x y) ∈ E i)) →
      M * n ≤ distinctDistances A

/-- Planar heavy-isometry scarcity: for every fixed `H ≥ 1`, sufficiently large `n`-point
isosceles-free sets `A ⊆ ℝ²` admit at most `n / H` planar isometries mapping at least `n / H`
points of `A` into `A`. -/
def H2 : Prop :=
  ∀ H : ℕ, 1 ≤ H → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℝ², A.card = n → (A : Set ℝ²).IsIsoscelesFree →
      ∀ R : Finset (ℝ² ≃ᵢ ℝ²),
        (∀ f ∈ R, n ≤ H * (A.filter fun x => f x ∈ A).card) → H * R.card ≤ n

/-- Inverse bounded-defect consistent chart cover for linear-distance isosceles-free planar sets. -/
def H3 : Prop :=
  ∀ M : ℕ, ∃ k m e b N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℝ², A.card = n → (A : Set ℝ²).IsIsoscelesFree →
      distinctDistances A < M * n →
      ∃ (c : Fin k → ℝ² → ℝ² → ℕ) (op : Fin k → ℕ → ℕ → ℕ)
        (W : Fin k → ℝ → Finset ℕ) (E : Fin k → Finset (ℝ × ℕ))
        (B : Finset (ℝ² × ℝ²)),
        (∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, c i x y = c i x z → y = z) ∧
        (∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, c i y z = op i (c i x y) (c i x z)) ∧
        (∀ i l, (W i l).card ≤ m) ∧
        (∑ i : Fin k, (E i).card) ≤ e * n ∧
        B.card ≤ b * n ∧
        (∀ x ∈ A, ∀ y ∈ A, (x, y) ∈ B ∨
          ∃ i : Fin k, c i x y ∈ W i (dist x y) ∨ (dist x y, c i x y) ∈ E i)

theorem main : H1 → H2 → H3 → OMA.R_Erdos657_erdos_657_R1.H2 := by
  intro h1 h2 h3 M
  obtain ⟨k, m, e, b, N₃, h3M⟩ := h3 M
  let K : ℕ := 16 ^ k * Nat.factorial k ^ 3
  let H : ℕ := 4 * (2 * K * k * (m * (M + 1) + e)) ^ 3 + 1
  obtain ⟨N₂, h2H⟩ := h2 H (Nat.le_add_left 1 _)
  refine ⟨max (max N₂ N₃) (max H (2 * K * b + 1)), ?_⟩
  intro n hn A hcard hiso
  by_cases hlt : distinctDistances A < M * n
  · have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hHn : H ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hKb : 2 * K * b < n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    exact h1 M k m e b n hHn hKb A hcard hiso
      (h2H n hn₂ A hcard hiso) (h3M n hn₃ A hcard hiso hlt)
  · exact le_of_not_gt hlt

end OMA.R_Erdos657_erdos_657_R1_H2_R1
