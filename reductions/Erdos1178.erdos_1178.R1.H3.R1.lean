import OMAReductions.R_Erdos1178_erdos_1178_R1

-- Reduction Erdos1178.erdos_1178.R1.H3.R1 of step Erdos1178.erdos_1178.R1.H3
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Reduction of Erdős Problem 1178 (`R1.H3.R1`)

Reduces `OMA.R_Erdos1178_erdos_1178_R1.H3` (the open Brown–Erdős–Sós conjecture for `e ≥ 4`)
completely out of `=o[atTop]`, `ℝ`, and `Filter.atTop` into the pure-`ℕ` inequality
`m * Hypergraph.configurationExtremalNumber n r ((r - 2) * e + 3) e ≤ n ^ 2` for every `m ≥ 1`
and all sufficiently large `n`.
-/

namespace OMA.R_Erdos1178_erdos_1178_R1_H3_R1

open Filter Asymptotics

def H1 : Prop :=
  (∀ r e : ℕ, 3 ≤ r → 4 ≤ e → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    m * Hypergraph.configurationExtremalNumber n r ((r - 2) * e + 3) e ≤ n ^ 2) →
  (
    ∀ r e : ℕ, 3 ≤ r → 4 ≤ e →
      (fun n ↦ (Hypergraph.configurationExtremalNumber n r ((r - 2) * e + 3) e : ℝ))
        =o[atTop] (fun n ↦ (n : ℝ) ^ 2)
  )

def H2 : Prop :=
  ∀ r e : ℕ, 3 ≤ r → 4 ≤ e → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    m * Hypergraph.configurationExtremalNumber n r ((r - 2) * e + 3) e ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1178_erdos_1178_R1_H3_R1
