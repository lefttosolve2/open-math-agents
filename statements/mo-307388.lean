import Mathlib

-- Credit: @menelikbaye-digitalmethod

/-!
# Simultaneous cyclic sums at different thresholds and displacements

Source: https://mathoverflow.net/questions/307388 (H. A. Helfgott).

Addition on Fin n is cyclic. Sort sites by decreasing weight once. Each
threshold cuts off a prefix, with ties included. Its length can be found by
binary search. At multiples of the block width, tabulate a cyclic correlation
for every displacement at once. The remaining part of each query reads fewer
than one block of individual values of f.

The theorem certifies the decomposition and the number of correlations and
individual summands. Using the source's O(n log n) FFT cost per correlation
and comparison sorting, this gives O(n^(3/2) log n) arithmetic and comparison
operations for n queries, including arbitrary, independently chosen shifts.
-/

namespace OMA.S_mo_307388
open Finset

noncomputable def order {n : ℕ} (ρ : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun j => -ρ j)

noncomputable def cutoff {n : ℕ} (ρ : Fin n → ℝ) (t : ℝ) : ℕ :=
  (univ.filter fun j => t ≤ ρ (order ρ j)).card

def width (n : ℕ) : ℕ := n.sqrt + 1

noncomputable def table {n : ℕ} (f ρ : Fin n → ℝ) (block : ℕ) (shift : Fin n) : ℝ :=
  ∑ x : Fin n, (if ((order ρ).symm x).val < block*width n then (1:ℝ) else 0) * f (x+shift)

def atRank {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (j : ℕ) : Fin n :=
  if h : j < n then σ ⟨j,h⟩ else σ 0

theorem main : ∀ (n : ℕ) [NeZero n] (f ρ δ : Fin n → ℝ) (shift : Fin n → Fin n),
    (∀ x, ρ x ∈ Set.Icc (0:ℝ) 1) → (∀ i, δ i ∈ Set.Icc (0:ℝ) 1) →
    Antitone (ρ ∘ order ρ) ∧ n / width n + 1 ≤ width n ∧
    ∀ i, let c := cutoff ρ (δ i)
         let b := c / width n
         (∀ j : Fin n, j.val < c ↔ δ i ≤ ρ (order ρ j)) ∧
         b ≤ n / width n ∧ c % width n < width n ∧
         (∑ x : Fin n, if δ i ≤ ρ x then f (x+shift i) else 0) =
           table f ρ b (shift i) + ∑ j ∈ range (c % width n),
             f (atRank (order ρ) (b*width n+j) + shift i) := by
  sorry

end OMA.S_mo_307388
