import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

/-!
# Minimal graphs with a prescribed number of spanning trees: an integer core for `α(n) = o(log n)`

The target is a real little-o statement against the natural logarithm. `H2` is the integer core:
for every `k ≥ 1`, eventually `k α(n) ≤ log₂ n` with `log₂ = Nat.log 2`. `H1` is the bridge:
`log₂ n ≤ log n / log 2 ≤ 2 log n`, so `α(n) ≤ (2/k) log n`, and `2/k` is below any `c > 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

/-- Bridge: the integer binary-logarithm bounds for every `k` give the real little-o statement. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → k * α n ≤ Nat.log 2 n) →
    (fun n : ℕ => (α n : ℝ)) =o[Filter.atTop] (fun n : ℕ => Real.log n)

/-- Integer core: for every `k ≥ 1`, eventually `k α(n) ≤ log₂ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → k * α n ≤ Nat.log 2 n

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1
