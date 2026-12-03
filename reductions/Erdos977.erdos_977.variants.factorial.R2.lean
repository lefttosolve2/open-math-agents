import FormalConjectures.ErdosProblems.«977»

/-!
# Erdős Problem 977: an integer core for `P(n! + 1) / n → ∞`

The target asks that `P(n! + 1) / n → ∞` over the reals. `H2` is the integer core: for every
natural `K`, eventually `K * n ≤ P(n! + 1)`. `H1` is the bridge: given a real bound `b`, take `K = ⌈b⌉`;
then `b ≤ K ≤ P(n! + 1) / n` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos977_erdos_977_variants_factorial_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `K * n ≤ P(n! + 1)` for every `K` give `P(n! + 1) / n → ∞`. -/
def H1 : Prop :=
  (∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * n ≤ Nat.maxPrimeFac (n.factorial + 1)) →
    Tendsto (fun n : ℕ ↦ ((Nat.maxPrimeFac (n.factorial + 1) : ℕ) : ℝ) / (n : ℝ)) atTop atTop

/-- Integer core: for every `K`, eventually `K * n ≤ P(n! + 1)`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * n ≤ Nat.maxPrimeFac (n.factorial + 1)

theorem main : H1 → H2 → type_of% @Erdos977.erdos_977.variants.factorial := fun h1 h2 => h1 h2

end OMA.R_Erdos977_erdos_977_variants_factorial_R2
