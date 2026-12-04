import FormalConjectures.ErdosProblems.«1135»
import Mathlib

/-!
# Syracuse map two-pillar decomposition for Erdős Problem 1135 (Collatz Conjecture)

Decomposes the Collatz conjecture (`∀ n > 0, ∃ m, collatzStep^[m] n = 1`) into its
canonical dynamical-systems pillars via the accelerated Syracuse map
`syr m = (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2` on odd positive integers:
- `H1`: Syracuse bridge and pigeonhole periodicity — every positive integer reaches its
  odd part under `collatzStep`, every odd `m` reaches its odd Syracuse image `syr m` in
  `≥ 1` Collatz steps, and any bounded Syracuse orbit is eventually periodic. (Provable.)
- `H2`: No divergent Syracuse orbits — for every odd `m`, `k ↦ syr^[k] m` is bounded. (Open.)
- `H3`: No non-trivial odd Syracuse cycles — no odd `m > 1` satisfies `syr^[p] m = m`
  for any period `p ≥ 1`. (Open.)

Inside `main`, any `n > 0` flows to its odd part `m₀`, whose Syracuse orbit is bounded
by `H2`, hence hits a periodic point `m = syr^[k] m₀` by `H1`; since `m` is odd and
`H3` forbids `1 < m`, necessarily `m = 1`, yielding `collatzStep^[t] n = 1`.
-/

namespace OMA.R_Erdos1135_erdos_1135_R4

open CollatzConjecture Function

/-- Syracuse reachability and bounded-orbit periodicity bridge (provable). -/
def H1 : Prop :=
  let syr := fun m : ℕ => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2
  (∀ n : ℕ, 0 < n →
    let m₀ := n / 2 ^ n.factorization 2
    Odd m₀ ∧ ∃ t : ℕ, collatzStep^[t] n = m₀) ∧
  (∀ m : ℕ, Odd m →
    Odd (syr m) ∧ ∃ t : ℕ, 1 ≤ t ∧ collatzStep^[t] m = syr m) ∧
  (∀ m₀ B : ℕ, (∀ k : ℕ, syr^[k] m₀ ≤ B) →
    ∃ k p : ℕ, 1 ≤ p ∧ syr^[p] (syr^[k] m₀) = syr^[k] m₀)

/-- Pillar 1 (open): no odd positive integer has a divergent Syracuse trajectory. -/
def H2 : Prop :=
  let syr := fun m : ℕ => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2
  ∀ m : ℕ, Odd m → ∃ B : ℕ, ∀ k : ℕ, syr^[k] m ≤ B

/-- Pillar 2 (open): the Syracuse map has no non-trivial periodic cycle on odd `m > 1`. -/
def H3 : Prop :=
  let syr := fun m : ℕ => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2
  ∀ m p : ℕ, Odd m → 1 < m → 1 ≤ p → syr^[p] m ≠ m

theorem main : H1 → H2 → H3 → type_of% @Erdos1135.erdos_1135 := by
  intro h1 h2 h3 n hn
  let syr : ℕ → ℕ := fun m => (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2
  obtain ⟨hoddPart, hsyrStep, hpigeon⟩ := h1
  let m₀ : ℕ := n / 2 ^ n.factorization 2
  obtain ⟨hm₀_odd, t₀, ht₀⟩ := hoddPart n hn
  -- By induction on `k`, `syr^[k] m₀` is odd and reachable from `m₀` via `collatzStep`.
  have hreach : ∀ k : ℕ, Odd (syr^[k] m₀) ∧ ∃ t : ℕ, collatzStep^[t] m₀ = syr^[k] m₀ := by
    intro k
    induction k with
    | zero => exact ⟨hm₀_odd, 0, rfl⟩
    | succ k ih =>
      obtain ⟨hodd_k, t_k, ht_k⟩ := ih
      obtain ⟨hodd_next, t_step, _, ht_step⟩ := hsyrStep (syr^[k] m₀) hodd_k
      refine ⟨?_, t_step + t_k, ?_⟩
      · simpa only [Function.iterate_succ_apply'] using hodd_next
      · rw [Function.iterate_add_apply, ht_k, ht_step, Function.iterate_succ_apply']
  obtain ⟨B, hB⟩ := h2 m₀ hm₀_odd
  obtain ⟨k, p, hp, hcycle⟩ := hpigeon m₀ B hB
  obtain ⟨hodd_k, t_k, ht_k⟩ := hreach k
  have hpos_k : 0 < syr^[k] m₀ := by
    obtain ⟨r, hr⟩ := hodd_k
    omega
  have heq1 : syr^[k] m₀ = 1 := by
    by_contra hne1
    have hgt1 : 1 < syr^[k] m₀ := by omega
    exact h3 (syr^[k] m₀) p hodd_k hgt1 hp hcycle
  refine ⟨t_k + t₀, ?_⟩
  rw [Function.iterate_add_apply, ht₀, ht_k, heq1]

end OMA.R_Erdos1135_erdos_1135_R4
