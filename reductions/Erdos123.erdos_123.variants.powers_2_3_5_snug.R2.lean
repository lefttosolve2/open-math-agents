import FormalConjectures.ErdosProblems.«123»

-- Reduction Erdos123.erdos_123.variants.powers_2_3_5_snug.R2 of Erdős Problem 123 (snug 5-smooth)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` 5-Smooth & Rational-Slack Reduction of Erdős Problem 123 (`powers_2_3_5_snug`)

Eliminates `Submonoid.powers`, pointwise set multiplication `↑(powers 2) * ↑(powers 3) * ↑(powers 5)`,
`Erdos123.IsSnug`, and real `ε > 0` from `Erdos123.erdos_123.variants.powers_2_3_5_snug`:
1. `H1`: **5-Smooth Membership & Pure-`ℕ` Snugness Bridge** —
   (a) Exact equivalence `m ∈ (↑(powers 2) * ↑(powers 3) * ↑(powers 5) : Set ℕ) ↔ ∃ a b c, m = 2^a * 3^b * 5^c`.
   (b) For any `k ≥ 1`, `ε ≥ 1 / (k : ℝ)`, and nonempty `A : Finset ℕ` with witness `m` such that
       `∀ x ∈ A, m ≤ x ∧ k * x < (k + 1) * m`, we have `Erdos123.IsSnug ε A`.
2. `H2`: **Pure-`ℕ` 5-Smooth Snug Partition Core** — for every `k ≥ 1`, all sufficiently large `n`
   admit a nonempty `A : Finset ℕ` of `{2^a 3^b 5^c}` summing to `n` inside `[m, ((k+1)/k) m)`.
-/

namespace OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R2

open Filter Submonoid
open scoped Pointwise

/-- Exact characterization of 5-smooth numbers in `↑(powers 2) * ↑(powers 3) * ↑(powers 5)` and
pure-`ℕ` sufficient condition for `Erdos123.IsSnug ε A`. -/
def H1 : Prop :=
  (∀ m : ℕ,
    m ∈ ((powers (2 : ℕ) : Set ℕ) * (powers (3 : ℕ) : Set ℕ) * (powers (5 : ℕ) : Set ℕ)) ↔
      ∃ a b c : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c) ∧
  (∀ (k : ℕ) (ε : ℝ) (A : Finset ℕ) (m : ℕ),
    1 ≤ k → 1 / (k : ℝ) ≤ ε → A.Nonempty →
    (∀ x ∈ A, m ≤ x ∧ k * x < (k + 1) * m) →
    Erdos123.IsSnug ε A)

/-- Pure-`ℕ` snug 5-smooth representation core. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N,
    ∃ A : Finset ℕ, A.Nonempty ∧
      (∀ x ∈ A, ∃ a b c : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c) ∧
      (∃ m : ℕ, ∀ x ∈ A, m ≤ x ∧ k * x < (k + 1) * m) ∧
      ∑ x ∈ A, x = n

theorem main : H1 → H2 → type_of% @Erdos123.erdos_123.variants.powers_2_3_5_snug := by
  rintro ⟨hsmooth, hsnug⟩ hcore ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hcore (k + 1) (by omega)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  obtain ⟨A, hAne, hA5, ⟨m, hm⟩, hsum⟩ := hN n hn
  refine ⟨A, fun x hx => (hsmooth x).mpr (hA5 x hx), ?_, hsum⟩
  have hle : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε := by
    push_cast
    exact le_of_lt hk
  exact hsnug (k + 1) ε A m (by omega) hle hAne hm

end OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R2
