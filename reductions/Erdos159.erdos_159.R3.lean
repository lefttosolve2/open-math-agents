import FormalConjectures.ErdosProblems.«159»

/-!
# Erdős Problem 159: an integer core for `R(C_4, K_n) ≤ C n^(2 - c)`

The target asks for real constants `c > 0` and `C` with a real-exponent bound `C n^(2-c)`.
`H2` is the integer core with exponent `c = 1/k`: a positive integer `k` and an integer `C` with
`R(C_4, K_n)^k ≤ C^k n^(2k - 1)` for all `n ≥ 1` (all powers natural). `H1` is the bridge: taking
the `k`-th root, `(C n^(2 - 1/k))^k = C^k n^(2k-1)` with real powers, and strict monotonicity of
`x ↦ x^k` on `[0, ∞)` gives the real bound.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos159_erdos_159_R3

/-- Bridge: the integer `k`-th power bound implies the real-exponent bound with `c = 1/k`. -/
def H1 : Prop :=
  (∃ k C : ℕ, 0 < k ∧ ∀ n : ℕ, 1 ≤ n →
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin n)) ^ k
        ≤ C ^ k * n ^ (2 * k - 1)) →
    ∃ (c : ℝ) (_ : 0 < c) (C : ℝ),
      ∀ (n : ℕ), 1 ≤ n →
        (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2 - c)

/-- Integer core: `R(C_4, K_n)^k ≤ C^k n^(2k-1)` for all `n ≥ 1`, for some `k ≥ 1` and `C`. -/
def H2 : Prop :=
  ∃ k C : ℕ, 0 < k ∧ ∀ n : ℕ, 1 ≤ n →
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin n)) ^ k
      ≤ C ^ k * n ^ (2 * k - 1)

theorem main : H1 → H2 → type_of% @Erdos159.erdos_159 := fun h1 h2 => h1 h2

end OMA.R_Erdos159_erdos_159_R3
