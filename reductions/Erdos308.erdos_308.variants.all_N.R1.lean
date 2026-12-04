import FormalConjectures.ErdosProblems.«308»

-- Reduction Erdos308.erdos_308.variants.all_N.R1
-- Credit: @DiscoCharlie

/-!
# Downward-Closure Equivalence for Erdős Problem 308 (All $N \ge 1$)

Because `representable N` always contains $1$ and is bounded above by $N$, having the interval
shape $\{1, \dots, m\}$ is equivalent to single-step downward closure:
`IsRepresentable N (k + 1) → IsRepresentable N k` for all $k \ge 1$.
-/

namespace OMA.R_Erdos308_erdos_308_variants_all_N_R1

open Erdos308

/--
Downward-closure equivalence: for every $N \ge 1$, `representable N` equals `Set.Icc 1 m` for some
$m$ if and only if whenever $k + 1$ ($k \ge 1$) is representable as a sum of distinct unit
fractions from $\{1, \dots, N\}$, so is $k$.
-/
def H1 : Prop :=
  (∀ N ≥ 1, ∃ m, representable N = Set.Icc 1 m) ↔
  (∀ N ≥ 1, ∀ k : ℕ, 1 ≤ k → IsRepresentable N (k + 1) → IsRepresentable N k)

/--
Remaining open single-step decrement conjecture: for every $N \ge 1$ and $k \ge 1$, if $k + 1$
is a sum of distinct unit fractions with denominators in $\{1, \dots, N\}$, then so is $k$.
-/
def H2 : Prop :=
  ∀ N ≥ 1, ∀ k : ℕ, 1 ≤ k → IsRepresentable N (k + 1) → IsRepresentable N k

theorem main : H1 → H2 → type_of% @Erdos308.erdos_308.variants.all_N :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos308_erdos_308_variants_all_N_R1
