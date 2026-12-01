import FormalConjectures.ErdosProblems.«358»

/-!
# Erdős Problem 358 (prime sums of consecutive primes): an integer core for positive upper density

The target is `0 < upperDensity S` for `S` the set of `n` that are sums of consecutive primes,
a real `limsup` of partial densities. `H2` is the integer core: some natural `m ≥ 1` has
`N ≤ m · |S ∩ [0, N)|` for arbitrarily large `N ≥ 1`. `H1` is the bridge: the partial density is
then frequently at least `1/m`, the partial densities are bounded by `1`, so the `limsup` is at
least `1/m > 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R2

open Filter

/-- Bridge: a frequent integer lower bound on the counting function gives positive upper density. -/
def H1 : Prop :=
  (∃ m : ℕ, 1 ≤ m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      N ≤ m * ({n : ℕ | Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n |>.Nonempty} ∩
        Set.Iio N).ncard) →
    0 < {n : ℕ | Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n |>.Nonempty}.upperDensity

/-- Integer core: `|S ∩ [0, N)| ≥ N / m` for arbitrarily large `N`. -/
def H2 : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
    N ≤ m * ({n : ℕ | Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n |>.Nonempty} ∩
      Set.Iio N).ncard

theorem main : H1 → H2 →
    type_of% @Erdos358.erdos_358.variants.prime_set_density_representation :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R2
