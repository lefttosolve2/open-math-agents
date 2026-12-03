import Mathlib.Data.Fin.Basic

/-!
# An extremal problem in directed path systems
Source: https://mathoverflow.net/questions/277383

The question asks for estimates on the largest common length `L` of `n` distinct
simple directed paths on `n` vertices when the square in diagram (d) is forbidden.
That square has arcs `a → b`, `b → c`, `c → d`, and `a → d`, where each arc
means precedence along its own path and the four paths and vertices are distinct.

A path of length `L` has `L + 1` vertices. Since the ambient graph is arbitrary,
we represent each path by its ordered vertices; any such system can be realized
in the complete graph. The bounds below give an `O(n^(3/4))` upper estimate and
an `Ω(n^(1/4))` lower estimate for the extremal length.
-/

namespace OMA.S_mo_277383

/-- The first vertex occurs strictly before the second on the given path. -/
def Before {n L : ℕ} (path : Fin (L + 1) → Fin n) (a b : Fin n) : Prop :=
  ∃ i j, i < j ∧ path i = a ∧ path j = b

/-- The four arcs of diagram (d), along four distinct paths. -/
def HasSquare {n L : ℕ} (paths : Fin n → Fin (L + 1) → Fin n) : Prop :=
  ∃ v p : Fin 4 → Fin n, Function.Injective v ∧ Function.Injective p ∧
    Before (paths (p 0)) (v 0) (v 1) ∧
    Before (paths (p 1)) (v 1) (v 2) ∧
    Before (paths (p 2)) (v 2) (v 3) ∧
    Before (paths (p 3)) (v 0) (v 3)

/-- There are `n` distinct simple paths of length `L` avoiding diagram (d). -/
def SquareFreePathSystem (n L : ℕ) : Prop :=
  ∃ paths : Fin n → Fin (L + 1) → Fin n,
    Function.Injective paths ∧ (∀ p, Function.Injective (paths p)) ∧ ¬ HasSquare paths

/-- Nontrivial upper and lower estimates on the length in case (d). -/
theorem main :
    (∀ n L : ℕ, 0 < n → SquareFreePathSystem n L → L ^ 4 ≤ 12288 * n ^ 3) ∧
    (∀ n : ℕ, 2 ^ 20 ≤ n →
      ∃ L : ℕ, SquareFreePathSystem n L ∧ n ≤ (64 * L) ^ 4) := by sorry

end OMA.S_mo_277383
