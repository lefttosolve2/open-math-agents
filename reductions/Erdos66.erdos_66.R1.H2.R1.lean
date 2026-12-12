import OMAReductions.R_Erdos66_erdos_66_R1

-- Reduction Erdos66.erdos_66.R1.H2.R1 of step Erdos66.erdos_66.R1.H2
-- Credit: @Oceanswave

/-!
# Asymptotic-Tail & Small-Horizon Reduction for `Erdos66.erdos_66.R1.H2`

Reduces `OMA.R_Erdos66_erdos_66_R1.H2` (simultaneous finite rounding of the fractional weights
`p i = a * √((1 + log (i + 1)) / (i + 1))` for all horizons `N` and all `n ≤ N`) to an
**asymptotic-tail rounding core** on large horizons `N₀ ≤ N` with the centered quadratic bound
required only on the tail `N₀ ≤ n ≤ N` (`2 ≤ N₀`, `0 < a ≤ 1`, `1 ≤ D`):

* `H1`: **Weight Bound, Antidiagonal Convolution Envelope & Small-Horizon Rounding** —
  1. From `Real.log (i + 1) ≤ i`, proves `0 ≤ p i ∧ p i ≤ a` for all `a > 0` and `i : ℕ`.
  2. For any subset `S : Finset ℕ` and `d i = (if i ∈ S then 1 else 0) - p i`, bounds every
     entry `|d i| ≤ max 1 a` and proves the universal antidiagonal envelope
     `|sumConv d d n / Real.log n| ≤ (n + 1) * (max 1 a) ^ 2 / |Real.log n|`.
  3. Discharges bounded prefix discrepancy `|∑ i ∈ range (n + 1), d i| ≤ D` at every finite
     horizon `N` whenever `0 < a ≤ 1` and `1 ≤ D` via `round_prefix`.
* `H2`: **Asymptotic-Tail Rounding Core (`0 < a ≤ 1`, `1 ≤ D`, `2 ≤ N₀ ≤ N`, `N₀ ≤ n ≤ N`)** —
  eliminates all small-horizon cases `N < N₀` and all small-index quadratic constraints `n < N₀`
  (including the singular indices `n = 0, 1` where `Real.log n = 0`). Inside `main`, patching
  the error envelope `e` on the finite prefix `n < N₀` preserves `Tendsto e' atTop (𝓝 0)` and
  recovers the full `R1.H2` statement.
-/

namespace OMA.R_Erdos66_erdos_66_R1_H2_R1

open AdditiveCombinatorics Finset Filter
open scoped Topology

/-- Uniform weight bound `0 ≤ p i ≤ a`, universal antidiagonal quadratic envelope, and
finite-horizon prefix-discrepancy discharge for `0 < a ≤ 1` and `1 ≤ D`. -/
def H1 : Prop :=
  (∀ a : ℝ, 0 < a → ∀ i : ℕ,
    let p : ℕ → ℝ := fun j ↦ a * Real.sqrt ((1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1))
    0 ≤ p i ∧ p i ≤ a) ∧
  (∀ (a : ℝ), 0 < a → ∀ (S : Finset ℕ) (n : ℕ),
    let p : ℕ → ℝ := fun j ↦ a * Real.sqrt ((1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1))
    let d : ℕ → ℝ := fun j ↦ (if j ∈ S then 1 else 0) - p j
    |sumConv d d n / Real.log n| ≤ ((n + 1 : ℕ) : ℝ) * (max 1 a) ^ 2 / |Real.log n|) ∧
  (∀ (a D : ℝ), 0 < a → a ≤ 1 → 1 ≤ D → ∀ N : ℕ,
    let p : ℕ → ℝ := fun j ↦ a * Real.sqrt ((1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1))
    ∃ S : Finset ℕ, S ⊆ range (N + 1) ∧
      ∀ n ≤ N, |∑ i ∈ range (n + 1), ((if i ∈ S then (1 : ℝ) else 0) - p i)| ≤ D)

/-- Asymptotic-tail rounding core: `0 < a ≤ 1`, `1 ≤ D`, `2 ≤ N₀`, large horizons `N₀ ≤ N`,
with the quadratic convolution bound required only on the tail `N₀ ≤ n ≤ N`. -/
def H2 : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
  let p : ℕ → ℝ := fun i ↦ a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  ∃ D : ℝ, 1 ≤ D ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ N : ℕ, N₀ ≤ N → ∃ S : Finset ℕ, S ⊆ range (N + 1) ∧
      let d : ℕ → ℝ := fun i ↦ (if i ∈ S then 1 else 0) - p i
      (∀ n ≤ N, |∑ i ∈ range (n + 1), d i| ≤ D) ∧
      (∀ n : ℕ, N₀ ≤ n → n ≤ N → |sumConv d d n / Real.log n| ≤ e n)

theorem main : H1 → H2 → OMA.R_Erdos66_erdos_66_R1.H2 := by
  intro h1 h2
  obtain ⟨_, hconv_bd, hsmall⟩ := h1
  obtain ⟨a, ha0, ha1, D, hD1, N₀, _, e, he, htail⟩ := h2
  let e' : ℕ → ℝ := fun n ↦
    if n < N₀ then ((n + 1 : ℕ) : ℝ) * (max 1 a) ^ 2 / |Real.log n| else e n
  have he' : Tendsto e' atTop (𝓝 0) := by
    refine he.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩)
    dsimp only [e']
    rw [if_neg (by omega)]
  refine ⟨a, ha0, D, by linarith, e', he', fun N => ?_⟩
  by_cases hN : N < N₀
  · obtain ⟨S, hSsub, hSdisc⟩ := hsmall a D ha0 ha1 hD1 N
    refine ⟨S, hSsub, fun n hn => ⟨hSdisc n hn, ?_⟩⟩
    have hn0 : n < N₀ := by omega
    dsimp only [e']
    rw [if_pos hn0]
    exact hconv_bd a ha0 S n
  · obtain ⟨S, hSsub, hSdisc, hSquad⟩ := htail N (by omega)
    refine ⟨S, hSsub, fun n hn => ⟨hSdisc n hn, ?_⟩⟩
    by_cases hn0 : n < N₀
    · dsimp only [e']
      rw [if_pos hn0]
      exact hconv_bd a ha0 S n
    · dsimp only [e']
      rw [if_neg hn0]
      exact hSquad n (by omega) hn

end OMA.R_Erdos66_erdos_66_R1_H2_R1
