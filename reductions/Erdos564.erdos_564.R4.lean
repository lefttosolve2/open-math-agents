import FormalConjectures.ErdosProblems.«564»
import Mathlib

/-!
# Ordered-triple 2-coloring reduction for Erdős Problem 564

Reduces the doubly-exponential lower bound `2 ^ 2 ^ (c * n) ≤ hypergraphRamsey 3 n`
directly to explicit 2-colorings of strictly increasing triples on `Fin (2 ^ 2 ^ (n / d))`:
- `H1`: 3-uniform Ramsey finiteness and ordered-triple lower-bound bridge —
  for any `m n : ℕ`, if there exists a 2-coloring `c : Fin m → Fin m → Fin m → Bool`
  of strictly increasing triples with no monochromatic `n`-subset, then
  `m < hypergraphRamsey 3 n` (requires proving 3-uniform hypergraph Ramsey finiteness
  so the `sInf` defining `hypergraphRamsey 3 n` is nonempty, plus lifting ordered
  triples to unordered 3-element `Finset`s).
- `H2`: Open pure-combinatorial core — existence of `d ≥ 1` and `K` such that for
  every `n ≥ K`, `Fin (2 ^ 2 ^ (n / d))` admits a 2-coloring of strictly increasing
  triples with no monochromatic `n`-subset (eliminating `hypergraphRamsey`, `ℝ`,
  `rpow`, `Filter.atTop`, and unordered hyperedge colorings).
-/

namespace OMA.R_Erdos564_erdos_564_R4

open Filter Combinatorics Finset

/-- 3-uniform Ramsey finiteness and ordered-triple lower-bound bridge. -/
def H1 : Prop :=
  ∀ m n : ℕ,
    (∃ c : Fin m → Fin m → Fin m → Bool,
      ∀ S : Finset (Fin m), S.card = n → ∀ b : Bool,
        ∃ i ∈ S, ∃ j ∈ S, ∃ l ∈ S, i < j ∧ j < l ∧ c i j l ≠ b) →
    m < hypergraphRamsey 3 n

/-- Open pure-combinatorial ordered-triple tower core on `Fin (2 ^ 2 ^ (n / d))`. -/
def H2 : Prop :=
  ∃ d K : ℕ, 1 ≤ d ∧ ∀ n : ℕ, K ≤ n →
    ∃ c : Fin (2 ^ 2 ^ (n / d)) → Fin (2 ^ 2 ^ (n / d)) → Fin (2 ^ 2 ^ (n / d)) → Bool,
      ∀ S : Finset (Fin (2 ^ 2 ^ (n / d))), S.card = n → ∀ b : Bool,
        ∃ i ∈ S, ∃ j ∈ S, ∃ l ∈ S, i < j ∧ j < l ∧ c i j l ≠ b

theorem main : H1 → H2 → type_of% @Erdos564.erdos_564 := by
  intro h1 h2
  obtain ⟨d, K, hd, hcol⟩ := h2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let c : ℝ := 1 / (2 * (d : ℝ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (max K d)] with n hn
  have hnK : K ≤ n := (le_max_left K d).trans hn
  have hnd : d ≤ n := (le_max_right K d).trans hn
  have hlt : 2 ^ 2 ^ (n / d) < hypergraphRamsey 3 n := h1 _ _ (hcol n hnK)
  have hle_nat : 2 ^ 2 ^ (n / d) ≤ hypergraphRamsey 3 n := hlt.le
  have hexp_le : c * (n : ℝ) ≤ ((n / d : ℕ) : ℝ) := by
    have hdiv_mod : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    have hmod_lt : n % d < d := Nat.mod_lt n (by omega)
    have hq_ge1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hnat : n ≤ 2 * d * (n / d) := by nlinarith
    have hreal : (n : ℝ) ≤ 2 * (d : ℝ) * ((n / d : ℕ) : ℝ) := by exact_mod_cast hnat
    dsimp [c]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hpow1 : (2 : ℝ) ^ (c * (n : ℝ)) ≤ ((2 ^ (n / d) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
  have hpow2 : (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) ≤ ((2 ^ 2 ^ (n / d) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpow1
  exact hpow2.trans (by exact_mod_cast hle_nat)

end OMA.R_Erdos564_erdos_564_R4
