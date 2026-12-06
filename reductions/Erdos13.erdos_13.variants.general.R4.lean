import FormalConjectures.ErdosProblems.«13»

-- Reduction Erdos13.erdos_13.variants.general.R4 of Erdős Problem 13 (general r-summand variant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Base Cases `r = 0, 1` (Primitive-Set Bound `|A| ≤ ⌈N/2⌉`) & Pure-`ℕ` Reduction of Erdős #13 (General)

Reduces `Erdos13.erdos_13.variants.general` by completely solving `r = 0` and `r = 1` and
eliminating `ℝ` division for `r ≥ 2`:
1. `H1`: **Base Cases `r = 0, 1` & Integer-Slack Bridge** —
   (a) For `r = 0`, any forbidden-free `A ⊆ Icc 1 N` is empty (`A.card = 0`).
   (b) For `r = 1` (primitive / divisibility-antichain subsets of `{1, ..., N}`), every such `A`
       satisfies `2 * A.card ≤ N + 1` (via the odd-part injection into odd integers in `[1, N]`).
   (c) For all `r, N, K : ℕ`, `(r + 1) * A.card ≤ N + K → (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + K`.
2. `H2`: **Pure-`ℕ` `r ≥ 2` Core** — for every `r ≥ 2`, existence of `K : ℕ` such that every
   forbidden-`r`-sum-free `A ⊆ Icc 1 N` satisfies `(r + 1) * A.card ≤ N + K`.
-/

namespace OMA.R_Erdos13_erdos_13_variants_general_R4

open Finset

/-- Complete proof of `r = 0` and the primitive-set theorem `2 * |A| ≤ N + 1` for `r = 1`, plus
the pure-`ℕ` to `ℝ` slack bridge. -/
def H1 : Prop :=
  (∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ b : Fin 0 → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    A.card = 0) ∧
  (∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ b : Fin 1 → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    2 * A.card ≤ N + 1) ∧
  (∀ r N K c : ℕ, (r + 1) * c ≤ N + K → (c : ℝ) ≤ (N : ℝ) / ((r : ℝ) + 1) + (K : ℝ))

/-- Pure-`ℕ` core for `r ≥ 2`: integer-slack bound `(r + 1) * A.card ≤ N + K`. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ K : ℕ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (r + 1) * A.card ≤ N + K

theorem main : H1 → H2 → type_of% @Erdos13.erdos_13.variants.general := by
  rintro ⟨hr0, hr1, hcast⟩ hcore r
  match r with
  | 0 =>
    refine ⟨0, fun N A hsub hfree => ?_⟩
    have hc0 : A.card = 0 := hr0 N A hsub hfree
    rw [hc0]
    simp only [Nat.cast_zero, zero_add, add_zero]
    positivity
  | 1 =>
    refine ⟨1, fun N A hsub hfree => ?_⟩
    have hle : (1 + 1) * A.card ≤ N + 1 := hr1 N A hsub hfree
    simpa using hcast 1 N 1 A.card hle
  | r + 2 =>
    obtain ⟨K, hK⟩ := hcore (r + 2) (by omega)
    refine ⟨(K : ℝ), fun N A hsub hfree => ?_⟩
    have hle := hK N A hsub hfree
    simpa using hcast (r + 2) N K A.card hle

end OMA.R_Erdos13_erdos_13_variants_general_R4
