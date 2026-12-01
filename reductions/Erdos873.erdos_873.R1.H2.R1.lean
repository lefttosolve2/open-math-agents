import OMAReductions.R_Erdos873_erdos_873_R1

-- Reduction Erdos873.erdos_873.R1.H2.R1 of step Erdos873.erdos_873.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 873 (`R1.H2.R1`)

Reduces `OMA.R_Erdos873_erdos_873_R1.H2` completely out of `ℝ`, `Real.rpow`, and `Filter.atTop`
into the pure-`ℕ` power inequality
`((Finset.range (2 ^ m)).filter (fun i => (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card ^ d < 2 ^ m`
for all sufficiently large `m`, lifting back via `d`-th roots (`lt_of_pow_lt_pow_left₀`).
-/

namespace OMA.R_Erdos873_erdos_873_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
      ((Finset.range (2 ^ m)).filter (fun i =>
        (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card ^ d < 2 ^ m) →
  (
    ∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
      ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
        (((Finset.range (2 ^ m)).filter (fun i =>
          (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card : ℝ) <
            ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  )

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
      ((Finset.range (2 ^ m)).filter (fun i =>
        (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card ^ d < 2 ^ m

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos873_erdos_873_R1_H2_R1
