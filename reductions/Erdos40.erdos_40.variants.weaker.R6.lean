import FormalConjectures.ErdosProblems.«40»

-- Reduction Erdos40.erdos_40.variants.weaker.R6 of Erdős Problem 40 (weaker variant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Monotone Weight & Unordered-Pair `sumRep` Reduction of Erdős Problem 40 (weaker)

Reduces the weaker Erdős Problem 40 (`∃ g : ℕ → ℝ, Tendsto g atTop atTop ∧ Erdos40For g`) to a
pure-`ℕ` monotone diverging-weight conjecture using **unordered** sum representations
`a ≤ n - a` (`2 * a ≤ n`):

1. `H1`: **Unordered-Pair `sumRep` & `ℕ∞`-`limsup` Equivalence Bridge** — proves for every
   `A : Set ℕ` that `limsup (fun N => (sumRep A N : ℕ∞)) atTop = ⊤` if and only if the unordered
   representation count `#{a ∈ [0, n] | a ∈ A ∧ n - a ∈ A ∧ 2 * a ≤ n}` is unbounded over `n : ℕ`.
2. `H2`: **Monotone Diverging-Weight Unordered-Pair Core** — eliminates `ℝ`, `Real.sqrt`,
   `=O[atTop]`, `sumRep`, `ℕ∞`, and `Filter.limsup` completely.

`main` lifts the monotone `ℕ` weight `g` to `ℝ`, translates `=O[atTop]` into the quadratic `ℕ`
lower bound, applies `H2`, and closes via `H1`.
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R6

open AdditiveCombinatorics Filter Real Set Finset
open scoped Classical

/-- Exact equivalence between `limsup (sumRep A N : ℕ∞) = ⊤` and unboundedness of unordered
sum representations `a + (n - a) = n` with `2 * a ≤ n`. -/
def H1 : Prop :=
  ∀ A : Set ℕ,
    limsup (fun N : ℕ => (sumRep A N : ℕ∞)) atTop = ⊤ ↔
      ∀ K : ℕ, ∃ n : ℕ,
        K ≤ ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ 2 * a ≤ n)).card

/-- Pure-`ℕ` monotone diverging-weight unordered-pair core: there exists a monotone unbounded
positive sequence `g : ℕ → ℕ` such that every `A : Set ℕ` with
`N ≤ (C * g N * |A ∩ [1, N]|)^2` eventually has arbitrarily many unordered representations
`a + (n - a) = n` (`2 * a ≤ n`). -/
def H2 : Prop :=
  ∃ g : ℕ → ℕ, Monotone g ∧ (∀ n : ℕ, 1 ≤ g n) ∧ (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ g n) ∧
    ∀ A : Set ℕ,
      (∃ C N0 : ℕ, 1 ≤ C ∧ ∀ N ≥ N0,
        N ≤ (C * g N * ((Finset.Icc 1 N).filter (· ∈ A)).card) ^ 2) →
      ∀ K : ℕ, ∃ n : ℕ,
        K ≤ ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ 2 * a ≤ n)).card

theorem main : H1 → H2 → type_of% @Erdos40.erdos_40.variants.weaker := by
  rintro h1 ⟨g, _hmono, hg1, hgunb, h2⟩
  refine ⟨fun n => (g n : ℝ), ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    obtain ⟨N, hN⟩ := hgunb M
    exact ⟨N, fun n hn => hM.trans (by exact_mod_cast hN n hn)⟩
  · intro A hO
    rw [Asymptotics.isBigO_iff] at hO
    obtain ⟨c, hc⟩ := hO
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hc
    obtain ⟨C0, hC0⟩ := exists_nat_ge (max c 1)
    let C : ℕ := max C0 1
    have hC1 : 1 ≤ C := le_max_right _ _
    have hc_le_C : c ≤ (C : ℝ) :=
      (le_max_left c 1).trans (hC0.trans (by exact_mod_cast le_max_left C0 1))
    have hquad : ∃ C' N' : ℕ, 1 ≤ C' ∧ ∀ N ≥ N',
        N ≤ (C' * g N * ((Finset.Icc 1 N).filter (· ∈ A)).card) ^ 2 := by
      refine ⟨C, N0, hC1, fun N hN => ?_⟩
      have hbd := hN0 N hN
      have hg_pos : (0 : ℝ) < (g N : ℝ) := by exact_mod_cast (by have := hg1 N; omega : 0 < g N)
      rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hg_pos.le),
          Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbd
      have hcard_eq : (A ∩ Set.Icc 1 N).ncard = ((Finset.Icc 1 N).filter (· ∈ A)).card := by
        have hset : A ∩ Set.Icc 1 N = (((Finset.Icc 1 N).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Set.mem_setOf_eq,
            Finset.mem_Icc, and_comm]
        rw [hset, Set.ncard_coe_finset]
      rw [hcard_eq] at hbd
      have hsqrt_le : Real.sqrt (N : ℝ) ≤
          (C : ℝ) * (g N : ℝ) * (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) := by
        have h1' : Real.sqrt (N : ℝ) ≤ (c * (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) * (g N : ℝ) :=
          (div_le_iff₀ hg_pos).mp hbd
        have h2' : c * (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤
            (C : ℝ) * (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hc_le_C (Nat.cast_nonneg _)
        have h3' : (c * (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) * (g N : ℝ) ≤
            ((C : ℝ) * (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) * (g N : ℝ) :=
          mul_le_mul_of_nonneg_right h2' hg_pos.le
        linarith
      have hsq : (N : ℝ) ≤ ((C : ℝ) * (g N : ℝ) * (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) ^ 2 := by
        calc (N : ℝ) = (Real.sqrt (N : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
          _ ≤ ((C : ℝ) * (g N : ℝ) * (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      exact_mod_cast hsq
    exact (h1 A).mpr (h2 A hquad)

end OMA.R_Erdos40_erdos_40_variants_weaker_R6
