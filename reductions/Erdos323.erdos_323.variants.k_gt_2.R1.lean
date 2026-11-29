import FormalConjectures.ErdosProblems.«323»

/-!
# Erdős Problem 323 (k > 2): an integer core for `f_{k,k}(x) = o(x)`

The target asks, for every `k > 2`, that `f_{k,k}(x) = o(x)` over the reals. `H2` is the integer
core: for every `k > 2` and `m ≥ 1`, eventually `m * f_{k,k}(x) ≤ x`. `H1` is the bridge: given `c > 0`,
pick `m` with `1/m < c`; then `f_{k,k}(x) ≤ x / m ≤ c x` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1

open Filter Asymptotics

/-- Bridge: the integer bounds `m * f_{k,k}(x) ≤ x` for every `m ≥ 1` give `f_{k,k}(x) = o(x)`. -/
def H1 : Prop :=
  (∀ k > 2, ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → m * Erdos323.f k k x ≤ x) →
    ∀ k > 2, (fun (x : ℕ) ↦ (Erdos323.f k k x : ℝ)) =o[atTop] (fun (x : ℕ) ↦ (x : ℝ))

/-- Integer core: for every `k > 2` and `m ≥ 1`, eventually `m * f_{k,k}(x) ≤ x`. -/
def H2 : Prop :=
  ∀ k > 2, ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → m * Erdos323.f k k x ≤ x

theorem main : H1 → H2 → type_of% @Erdos323.erdos_323.variants.k_gt_2 := fun h1 h2 => h1 h2

end OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1
