import FormalConjectures.ErdosProblems.«895»

-- Reduction Erdos895.erdos_895.variants.hindman.R1
-- Credit: @DiscoCharlie

/-!
# Base-Case Elimination and Subset-Sum Formulation of Erdős–Hajnal Problem 895 (Hindman)

Resolves $k = 0$ and $k = 1$ unconditionally and eliminates the existential independent set `I`
by reducing the Hindman conjecture for $k \ge 2$ directly to strictly increasing positive tuples
$a : \mathrm{Fin}\,k \to \mathbb{N}$ with $\sum_i a_i \le n$ whose nonempty subset sums are
pairwise non-adjacent in $G$.
-/

namespace OMA.R_Erdos895_erdos_895_variants_hindman_R1

open Filter Erdos895

/--
Equivalence solving $k = 0, 1$ and rewriting the $k \ge 2$ independent Hindman set existence
directly in terms of non-adjacent nonempty subset sums inside `[1, n]`.
-/
def H1 : Prop :=
  (∀ k : ℕ, ∀ᶠ n in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
    ∃ a : Fin k → ℕ, StrictMono a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
      Subtype.val '' I = {m | ∃ S : Finset (Fin k), S.Nonempty ∧ m = ∑ i ∈ S, a i}) ↔
  (∀ (k : ℕ) (hk : 2 ≤ k), ∀ᶠ n in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
    ∃ a : Fin k → ℕ, StrictMono a ∧ 1 ≤ a ⟨0, by omega⟩ ∧ (∑ i : Fin k, a i) ≤ n ∧
      ∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty →
        ∀ (hS : ∑ i ∈ S, a i ∈ Set.Icc 1 n) (hT : ∑ i ∈ T, a i ∈ Set.Icc 1 n),
          ¬ G.Adj ⟨∑ i ∈ S, a i, hS⟩ ⟨∑ i ∈ T, a i, hT⟩)

/--
Remaining open conjecture for $k \ge 2$: for sufficiently large $n$, every triangle-free graph on
$\{1, \dots, n\}$ admits strictly increasing positive $a_0 < \dots < a_{k-1}$ with
$\sum_i a_i \le n$ whose nonempty subset sums are pairwise non-adjacent.
-/
def H2 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k), ∀ᶠ n in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
    ∃ a : Fin k → ℕ, StrictMono a ∧ 1 ≤ a ⟨0, by omega⟩ ∧ (∑ i : Fin k, a i) ≤ n ∧
      ∀ S T : Finset (Fin k), S.Nonempty → T.Nonempty →
        ∀ (hS : ∑ i ∈ S, a i ∈ Set.Icc 1 n) (hT : ∑ i ∈ T, a i ∈ Set.Icc 1 n),
          ¬ G.Adj ⟨∑ i ∈ S, a i, hS⟩ ⟨∑ i ∈ T, a i, hT⟩

theorem main : H1 → H2 → type_of% @Erdos895.erdos_895.variants.hindman :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos895_erdos_895_variants_hindman_R1
