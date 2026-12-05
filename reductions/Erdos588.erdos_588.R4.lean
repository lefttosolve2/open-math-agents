import FormalConjectures.ErdosProblems.«588»
import Mathlib

/-!
# Pure-Finset collinear `k`-block extraction reduction for Erdős Problem 588

Reduces Erdős Problem 588 (`f_k(n) = o(n²)` for every `k ≥ 4`, where `f_k(n)` is
the maximum number of `k`-point lines determined by `n` planar points with no `k + 1`
collinear) directly to a pure `Finset (Finset ℝ²)` collinear `k`-block sparsity problem,
eliminating `AffineSubspace ℝ ℝ²`, `linesWithPointsFor`, `NonCollinearFor`, `sSup`,
and `Set.ncard`:
- `H1`: Collinear `k`-block extraction and pair-packing bound — for any `k ≥ 2` and
  finite `S : Finset ℝ²` with `NonCollinearFor (k + 1) S`, there exists a family
  `ℒ : Finset (Finset ℝ²)` of `k`-element collinear subsets of `S` with pairwise
  intersections of size at most `1`, `(linesWithPointsFor k S).ncard ≤ ℒ.card`, and
  `k * (k - 1) * ℒ.card ≤ S.card * (S.card - 1)`. (Provable.)
- `H2`: Open pure-Finset collinear `k`-block sparsity core — for every `k ≥ 4` and
  `ε > 0`, every sufficiently large `S : Finset ℝ²` admits at most `ε * |S|²` pairwise
  `≤ 1`-intersecting `k`-element collinear subsets `B ⊆ S`.
-/

namespace OMA.R_Erdos588_erdos_588_R4

open EuclideanGeometry Filter Asymptotics Finset
open scoped Classical

/-- Collinear `k`-block extraction and pair-packing bound `k(k-1)|ℒ| ≤ |S|(|S|-1)` (provable). -/
def H1 : Prop :=
  ∀ (k : ℕ) (S : Finset ℝ²), 2 ≤ k → NonCollinearFor (k + 1) (S : Set ℝ²) →
    ∃ ℒ : Finset (Finset ℝ²),
      (linesWithPointsFor k (S : Set ℝ²)).ncard ≤ ℒ.card ∧
      (∀ B ∈ ℒ, B ⊆ S ∧ B.card = k ∧ Collinear ℝ (B : Set ℝ²)) ∧
      (∀ B₁ ∈ ℒ, ∀ B₂ ∈ ℒ, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) ∧
      k * (k - 1) * ℒ.card ≤ S.card * (S.card - 1)

/-- Open pure-Finset collinear `k`-block sparsity core for every `k ≥ 4`. -/
def H2 : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ (S : Finset ℝ²) (ℒ : Finset (Finset ℝ²)), N ≤ S.card →
      (∀ B ∈ ℒ, B ⊆ S ∧ B.card = k ∧ Collinear ℝ (B : Set ℝ²)) →
      (∀ B₁ ∈ ℒ, ∀ B₂ ∈ ℒ, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      (ℒ.card : ℝ) ≤ ε * (S.card : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @Erdos588.erdos_588 := by
  intro h1 h2 k hk
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hN⟩ := h2 k hk ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos588.numLinesWithPointsMax k n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    unfold Erdos588.numLinesWithPointsMax
    apply csSup_le'
    rintro m ⟨S, hScard, hSfin, hSnc, rfl⟩
    apply Nat.le_floor
    let Sfin : Finset ℝ² := hSfin.toFinset
    have hScoe : (Sfin : Set ℝ²) = S := hSfin.coe_toFinset
    have hSfin_card : Sfin.card = n := by
      rw [← Set.ncard_eq_toFinset_card S hSfin]
      exact hScard
    have hSnc' : NonCollinearFor (k + 1) (Sfin : Set ℝ²) := by rwa [hScoe]
    obtain ⟨ℒ, hLle, hLcol, hLinter, _⟩ := h1 k Sfin (by omega) hSnc'
    have hLbound : (ℒ.card : ℝ) ≤ ε * (Sfin.card : ℝ) ^ 2 :=
      hN Sfin ℒ (by rw [hSfin_card]; exact hn) hLcol hLinter
    have hcast : ((linesWithPointsFor k S).ncard : ℝ) ≤ (ℒ.card : ℝ) := by
      rw [← hScoe]
      exact_mod_cast hLle
    rw [hSfin_card] at hLbound
    exact hcast.trans hLbound
  have hcast_max : (Erdos588.numLinesWithPointsMax k n : ℝ) ≤ (⌊ε * (n : ℝ) ^ 2⌋₊ : ℝ) := by
    exact_mod_cast hmax
  exact hcast_max.trans (Nat.floor_le (by positivity))

end OMA.R_Erdos588_erdos_588_R4
