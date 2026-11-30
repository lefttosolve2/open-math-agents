import OMAReductions.R_Erdos241_erdos_241_R1

-- Reduction Erdos241.erdos_241.R1.H2.R1 of step Erdos241.erdos_241.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cubic Cleared-Denominator Reduction of Erdős Problem 241 (`R1.H2.R1`)

Reduces `OMA.R_Erdos241_erdos_241_R1.H2` (the open asymptotic upper bound `f(N) ≤ (1 + o(1)) N^(1/3)`
for Sidon-like `B_3` sets) completely out of `∃ ε : ℕ → ℝ`, `=o[atTop]`, `Filter.atTop`, `ℝ`,
and cube roots `N ^ (1 / 3)` into the pure-`ℕ` cubic bound
`m ^ 3 * (Erdos241.f N 3) ^ 3 ≤ (m + 1) ^ 3 * N`, lifting back via the explicit `o(1)` excess
`ε N = max 0 ((Erdos241.f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) - 1)`.
-/

namespace OMA.R_Erdos241_erdos_241_R1_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    m ^ 3 * (Erdos241.f N 3) ^ 3 ≤ (m + 1) ^ 3 * N) →
  (
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ N in atTop, (Erdos241.f N 3 : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    m ^ 3 * (Erdos241.f N 3) ^ 3 ≤ (m + 1) ^ 3 * N

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos241_erdos_241_R1_H2_R1
