import OMAReductions.R_arxiv_2611_17855_R1_H2_R1
import Mathlib

/-!
# Incidence deficits and complementary partitions for index-one arrays

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2611.17855, Conjecture 2.15

Use a cell for a position-value pair and a block for the permutations
containing the pair. At the dense end, blocks of size n-3 generate
partitions of the point set. Count disjoint compatible pairs between
these blocks and other blocks, then combine two moments of the sizes.
-/

namespace OMA.R_arxiv_2611_17855_R1_H2_R1_H2_R1

open Finset OMA.S_arxiv_2611_17855
open scoped Classical

/-- No integral deficit distribution can obey these local capacities
in the specified range. The signed incidences p sum to zero. -/
def H1 : Prop :=
  ∀ (n y u : ℤ) (k : ℕ) (d p e : Fin k → ℤ), 48 ≤ n → 2*y ≤ n-8 →
    (1 ≤ y ∧ 0 ≤ u ∧ 2*u ≤ n ∧
    (k : ℤ) = n^2 - n + u ∧
    (∑ i, d i) = n*y + (n-3)*u ∧
    (∑ i, (d i)^2) = (n-3)*(n*y+(n-3)*u) - ((n-1)*(n-3)-y)*(y-2) ∧
    (∑ i, p i) = 0 ∧ (∑ i, e i) ≤ 1 ∧
    ∀ i, 0 ≤ e i ∧
      ((d i = -1 ∧ e i = 1 ∧ p i = 0) ∨
       (d i = 0 ∧ p i ≤ -(n+u-2)) ∨
       (d i = 1 ∧ p i ≤ 2) ∨
       (2 ≤ d i ∧ 2*d i < n ∧ p i ≤ (d i+1)*n + u - d i))) → False

/-- Extract the moment and incidence constraints. Cells are indexed
only when nonempty. The deficit d is n-3 minus the occupancy, u counts
rows without an empty cell and e marks cells of occupancy n-2. -/
def H2 : Prop :=
  ∀ (r : ℕ) (A : Finset (Equiv.Perm (Fin r))), IsIndexOneArray A →
    ∀ n y : ℤ, n = (r : ℤ) → y = (n-1)*(n-3) - (A.card : ℤ) →
    48 ≤ n → 2*y ≤ n-8 →
    ∃ (u : ℤ) (k : ℕ) (d p e : Fin k → ℤ),
    1 ≤ y ∧ 0 ≤ u ∧ 2*u ≤ n ∧
    (k : ℤ) = n^2 - n + u ∧
    (∑ i, d i) = n*y + (n-3)*u ∧
    (∑ i, (d i)^2) = (n-3)*(n*y+(n-3)*u) - ((n-1)*(n-3)-y)*(y-2) ∧
    (∑ i, p i) = 0 ∧ (∑ i, e i) ≤ 1 ∧
    ∀ i, 0 ≤ e i ∧
      ((d i = -1 ∧ e i = 1 ∧ p i = 0) ∨
       (d i = 0 ∧ p i ≤ -(n+u-2)) ∨
       (d i = 1 ∧ p i ≤ 2) ∨
       (2 ≤ d i ∧ 2*d i < n ∧ p i ≤ (d i+1)*n + u - d i))

/-- Extract two resolutions, the quadratic identity for block
intersections, and an exact local count at every outside point. -/
def H3 : Prop :=
  ∀ (n : ℕ) (A : Finset (Equiv.Perm (Fin n))), 4 ≤ n → IsIndexOneArray A →
    ∀ m : ℕ, m = A.card → ∃ B : Fin n × Fin n → Finset (Fin m),
    (∀ a : Fin m, ∀ i, ∃! j, a ∈ B (i,j)) ∧
    (∀ a : Fin m, ∀ j, ∃! i, a ∈ B (i,j)) ∧
    (∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) ∧
    (∀ a : Fin m, (∑ i, if a ∈ B i then (B i).card else 0) + 1 = m + n) ∧
    (∀ i j, ∑ t, (B i ∩ B t).card * (B t ∩ B j).card =
      (n-1)*(B i ∩ B j).card + (B i).card*(B j).card) ∧
    ∀ i, (B i).card < m → ∀ a : Fin m, a ∉ B i →
      ((univ : Finset (Fin n × Fin n)).filter (fun j =>
        i.1 ≠ j.1 ∧ i.2 ≠ j.2 ∧ a ∈ B j ∧ Disjoint (B i) (B j))).card + (B i).card + 2 = n

/-- Residual extremal problem for doubly resolved block systems. -/
def H4 : Prop :=
  ∀ (n m : ℕ) (B : Fin n × Fin n → Finset (Fin m)), 4 ≤ n →
    (n < 48 ∨ 2*m + 9*n < 2*n^2 + 14) →
    ((∀ a : Fin m, ∀ i, ∃! j, a ∈ B (i,j)) ∧
    (∀ a : Fin m, ∀ j, ∃! i, a ∈ B (i,j)) ∧
    (∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) ∧
    (∀ a : Fin m, (∑ i, if a ∈ B i then (B i).card else 0) + 1 = m + n) ∧
    (∀ i j, ∑ t, (B i ∩ B t).card * (B t ∩ B j).card =
      (n-1)*(B i ∩ B j).card + (B i).card*(B j).card) ∧
    ∀ i, (B i).card < m → ∀ a : Fin m, a ∉ B i →
      ((univ : Finset (Fin n × Fin n)).filter (fun j =>
        i.1 ≠ j.1 ∧ i.2 ≠ j.2 ∧ a ∈ B j ∧ Disjoint (B i) (B j))).card + (B i).card + 2 = n) →
    4*m ≤ n^2 + 8

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2611_17855_R1_H2_R1.H2 := by
  intro impossible dense build residual n hn A ha
  obtain ⟨B, blocks⟩ := build n A hn ha A.card rfl
  refine residual n A.card B hn ?_ blocks
  by_cases short : n < 48
  · exact Or.inl short
  right
  by_contra bad
  have hi : (2 : ℤ) * (n : ℤ)^2 + 14 ≤ 2 * (A.card : ℤ) + 9 * (n : ℤ) := by
    exact_mod_cast le_of_not_gt bad
  have h48 : (48 : ℤ) ≤ (n : ℤ) := by omega
  let y : ℤ := ((n : ℤ)-1)*((n : ℤ)-3) - (A.card : ℤ)
  have hy : 2*y ≤ (n : ℤ)-8 := by
    dsimp only [y]
    linarith only [hi]
  obtain ⟨u, k, d, p, e, h⟩ := dense n A ha n y rfl rfl h48 hy
  exact impossible n y u k d p e h48 hy h

end OMA.R_arxiv_2611_17855_R1_H2_R1_H2_R1
