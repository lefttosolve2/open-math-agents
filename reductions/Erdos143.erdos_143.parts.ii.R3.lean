import FormalConjectures.ErdosProblems.«143»

-- Reduction Erdos143.erdos_143.parts.ii.R3 of Erdős Problem 143 (part ii)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Dyadic-Block Counting Reduction of Erdős Problem 143 (part ii)

Reduces Erdős Problem 143 part (ii) (`WellSeparatedSet A → Summable (fun x : A => 1 / (x * log x))`)
to convergence of the `ℕ`-indexed dyadic-block density series
`∑_k |A ∩ [2^(k+1), 2^(k+2))| / ((k + 1) * 2^(k + 1))`:

1. `H1`: **1-Separation Finiteness & Dyadic Partial-Sum Dominance Bridge** — for every
   `WellSeparatedSet A`, there exists a constant `C0 ≥ 0` (bounding the at-most-one point in
   `A ∩ (1, 2)`) such that every finite partial sum over `F : Finset A` is bounded by
   `C0 + (1 / log 2) * ∑_{k < K} |A ∩ [2^(k+1), 2^(k+2))| / ((k + 1) * 2^(k + 1))`.
2. `H2`: **Dyadic Counting Series Convergence Core** — eliminates `Real.log` and subtype-indexed
   summability over `A` in favor of an `ℕ`-indexed nonnegative series of dyadic counts.

`main` applies `summable_of_sum_le` with `Summable.sum_le_tsum` to combine `H1` and `H2`.
-/

namespace OMA.R_Erdos143_erdos_143_parts_ii_R3

open Finset Real

/-- 1-separation finiteness and dyadic partial-sum dominance bridge for `WellSeparatedSet A`. -/
def H1 : Prop :=
  ∀ A : Set ℝ, Erdos143.WellSeparatedSet A →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ F : Finset A, ∃ K : ℕ,
      ∑ x ∈ F, 1 / ((x : ℝ) * Real.log (x : ℝ)) ≤
        C0 + (1 / Real.log 2) * ∑ k ∈ Finset.range K,
          ((A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard : ℝ) /
            (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))

/-- Dyadic counting series convergence core: for every `WellSeparatedSet A`, the dyadic-block
series `∑_k |A ∩ [2^(k+1), 2^(k+2))| / ((k + 1) * 2^(k + 1))` converges. -/
def H2 : Prop :=
  ∀ A : Set ℝ, Erdos143.WellSeparatedSet A →
    Summable (fun k : ℕ =>
      ((A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard : ℝ) /
        (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)))

theorem main : H1 → H2 → type_of% @Erdos143.erdos_143.parts.ii := by
  intro h1 h2 A hA
  obtain ⟨C0, hC0, hdom⟩ := h1 A hA
  have hsum : Summable (fun k : ℕ =>
      ((A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard : ℝ) /
        (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))) := h2 A hA
  let f : ℕ → ℝ := fun k =>
    ((A ∩ Set.Ico ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))).ncard : ℝ) /
      (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k => by dsimp [f]; positivity
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine summable_of_sum_le (c := C0 + (1 / Real.log 2) * ∑' k, f k) ?_ ?_
  · intro x
    have hx1 : (1 : ℝ) < (x : ℝ) := hA.1 x.2
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx1
    positivity
  · intro F
    obtain ⟨K, hK⟩ := hdom F
    have htsum : ∑ k ∈ Finset.range K, f k ≤ ∑' k, f k :=
      hsum.sum_le_tsum (Finset.range K) (fun k _ => hf_nonneg k)
    have hmul : (1 / Real.log 2) * ∑ k ∈ Finset.range K, f k ≤
        (1 / Real.log 2) * ∑' k, f k :=
      mul_le_mul_of_nonneg_left htsum (by positivity)
    exact hK.trans (add_le_add le_rfl hmul)

end OMA.R_Erdos143_erdos_143_parts_ii_R3
