import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R2

-- Reduction Erdos165.erdos_165.variants.conjecture.R2.H2.R1 of step Erdos165.erdos_165.variants.conjecture.R2.H2
-- Credit: @Oceanswave

/-!
# Cleared-Denominator Integer-Parameter Reduction of Erdős Problem 165 (`R2.H2.R1`)

Reduces `OMA.R_Erdos165_erdos_165_variants_conjecture_R2.H2` completely out of `ε : ℝ`,
`Filter.atTop`, and division `/` into the cleared-denominator inequality
`2 * (m : ℝ) * ((n : ℝ) + 1) * Real.log k ≤ ((m + 1 : ℕ) : ℝ) * k ^ 2`
for all `m ≥ 1` and all sufficiently large `k ≥ 2`.
-/

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1

open Filter SimpleGraph

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
      Minimal (fun H : SimpleGraph (Fin n) ↦ H.IndepSetFree k) G →
      (∀ S : Finset (Fin n), G.IsIndepSet S →
        ∃ T : Finset (Fin n), Disjoint S T ∧ G.IsNIndepSet (k - 1) T) →
      2 * (m : ℝ) * ((n : ℝ) + 1) * Real.log (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2) →
  (
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
        Minimal (fun H : SimpleGraph (Fin n) ↦ H.IndepSetFree k) G →
        (∀ S : Finset (Fin n), G.IsIndepSet S →
          ∃ T : Finset (Fin n), Disjoint S T ∧ G.IsNIndepSet (k - 1) T) →
        (n : ℝ) + 1 ≤ (1 + ε) * ((k : ℝ) ^ 2 / (2 * Real.log k))
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
      Minimal (fun H : SimpleGraph (Fin n) ↦ H.IndepSetFree k) G →
      (∀ S : Finset (Fin n), G.IsIndepSet S →
        ∃ T : Finset (Fin n), Disjoint S T ∧ G.IsNIndepSet (k - 1) T) →
      2 * (m : ℝ) * ((n : ℝ) + 1) * Real.log (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos165_erdos_165_variants_conjecture_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1
