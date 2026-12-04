import FormalConjectures.ErdosProblems.«66»
import Mathlib

/-!
# High-moment probabilistic method reduction for Erdős Problem 66

Reduces Erdős Problem 66 (`∃ A ⊆ ℕ, ∃ c ≠ 0, sumRep A n / log n → c`) to the
existence of finite-horizon probability distributions on `2^{[0..N]}` whose
normalized `2k`-th central moments of `sumRep S n - c * log n` sum to less than `1`.

Unlike `R1`, which fixes a deterministic weight sequence and requires bounded
prefix discrepancy, this reduction makes no assumption on the distribution `w`
and handles arbitrary dependent random sets on `{0, …, N}`:
- `H1`: High-moment Markov inequality, union bound, and Cantor-space compactness
  extract an infinite set `A` satisfying `|sumRep A n - c * log n| ≤ e n` for all `n`.
- `H2`: Open probabilistic core — existence of `c > 0`, `k ≥ 1`, an error envelope
  `e n = o(log n)`, and finite-horizon weights `w` with normalized `2k`-th central
  moment sum strictly less than the total weight.
-/

namespace OMA.R_Erdos66_erdos_66_R2

open AdditiveCombinatorics Finset Filter
open scoped Topology

/-- High-moment Markov, union-bound, and compactness extraction: if for every finite
horizon `N` a nonnegative weight `w` on subsets of `{0, …, N}` has normalized `2k`-th
central moment sum strictly less than its total weight, then an infinite set `A`
satisfies `|sumRep A n - c * log n| ≤ e n` for every `n`. -/
def H1 : Prop :=
  ∀ (c : ℝ) (k : ℕ) (e : ℕ → ℝ),
    0 < c → 1 ≤ k → (∀ n, 0 < e n) →
    (∀ N : ℕ, ∃ w : Finset ℕ → ℝ,
      (∀ S ∈ (range (N + 1)).powerset, 0 ≤ w S) ∧
      (∑ n ∈ range (N + 1),
        (∑ S ∈ (range (N + 1)).powerset,
          w S * ((sumRep (S : Set ℕ) n : ℝ) - c * Real.log n) ^ (2 * k)) / (e n) ^ (2 * k)) <
        ∑ S ∈ (range (N + 1)).powerset, w S) →
    ∃ A : Set ℕ, ∀ n : ℕ, |(sumRep A n : ℝ) - c * Real.log n| ≤ e n

/-- Open probabilistic core: existence of a positive constant `c`, moment order `2k`,
error envelope `e n = o(log n)`, and finite-horizon weights `w` on `2^{[0..N]}`
whose normalized `2k`-th central moment sum is strictly less than the total weight. -/
def H2 : Prop :=
  ∃ (c : ℝ) (k : ℕ) (e : ℕ → ℝ),
    0 < c ∧ 1 ≤ k ∧ (∀ n, 0 < e n) ∧
    Tendsto (fun n : ℕ => e n / Real.log n) atTop (𝓝 0) ∧
    ∀ N : ℕ, ∃ w : Finset ℕ → ℝ,
      (∀ S ∈ (range (N + 1)).powerset, 0 ≤ w S) ∧
      (∑ n ∈ range (N + 1),
        (∑ S ∈ (range (N + 1)).powerset,
          w S * ((sumRep (S : Set ℕ) n : ℝ) - c * Real.log n) ^ (2 * k)) / (e n) ^ (2 * k)) <
        ∑ S ∈ (range (N + 1)).powerset, w S

theorem main : H1 → H2 → type_of% @Erdos66.erdos_66 := by
  intro h1 h2
  obtain ⟨c, k, e, hc, hk, he_pos, he_lim, hw⟩ := h2
  obtain ⟨A, hA⟩ := h1 c k e hc hk he_pos hw
  refine ⟨A, c, hc.ne', ?_⟩
  have hdiff : Tendsto (fun n : ℕ => (sumRep A n : ℝ) / Real.log n - c) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he_lim
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    rw [Real.norm_eq_abs]
    have hrewrite : (sumRep A n : ℝ) / Real.log n - c =
        ((sumRep A n : ℝ) - c * Real.log n) / Real.log n := by
      field_simp [hlog_pos.ne']
    rw [hrewrite, abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right (hA n) hlog_pos.le
  simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := c))

end OMA.R_Erdos66_erdos_66_R2
