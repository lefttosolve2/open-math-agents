import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R2
import Mathlib

/-!
# Odd-Regular Handshaking Parity & Unit-Fraction Exponent Reduction (`Erdos147.janzer.R2.H2.R1`)

We deepen `OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2.H2` (the odd-regular case
`r = 2 * t + 1 ≥ 5` of Janzer's conjecture on Erdős Problem 147) by:

1. **Odd-Regular Handshaking Parity & Unit-Fraction Exponent Monotonicity (`H1`)**:
   - **(Handshaking Parity)**: every `(2 * t + 1)`-regular graph `H` on `Fin q` satisfies
     `Even q` and `(2 * t + 1) * q = 2 * H.edgeFinset.card`, showing that restricting to even
     vertex counts `Fin (2 * s)` loses no generality;
   - **(Unit-Fraction Exponent Dominance)**: for every `t ≥ 2` and `ε > 0`, there exists
     `m : ℕ` (`1 ≤ m`) with `(1 : ℝ) / m ≤ ε` such that
     `n ^ (2 - 2 / (2 * t + 1) + 1 / m) =O[atTop] n ^ (2 - 2 / (2 * t + 1) + ε)`.
2. **Even-Order Unit-Fraction Janzer Core (`H2`)**: restricts the target to even vertex counts
   `Fin (2 * s)` (`s > 0`) and discrete unit-fraction error exponents `ε = 1 / m` (`m ≥ 1`).
-/

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1

open Filter Asymptotics
open scoped Classical

/-- Odd-regular handshaking parity and unit-fraction asymptotic exponent dominance. -/
def H1 : Prop :=
  (∀ (t q : ℕ) (H : SimpleGraph (Fin q)), H.IsRegularOfDegree (2 * t + 1) →
    Even q ∧ (2 * t + 1) * q = 2 * H.edgeFinset.card) ∧
  (∀ (t : ℕ) (ε : ℝ), 2 ≤ t → 0 < ε →
    ∃ m : ℕ, 1 ≤ m ∧ (1 : ℝ) / (m : ℝ) ≤ ε ∧
      (fun n : ℕ => (n : ℝ) ^ (2 - 2 / ((2 * t + 1 : ℕ) : ℝ) + 1 / (m : ℝ))) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (2 - 2 / ((2 * t + 1 : ℕ) : ℝ) + ε)))

/-- Even-order, unit-fraction Janzer core for odd regular degrees `2 * t + 1` (`t ≥ 2`). -/
def H2 : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ m : ℕ, 1 ≤ m →
    (∀ (q : ℕ) (H : SimpleGraph (Fin q)), H.IsRegularOfDegree (2 * t + 1) →
      Even q ∧ (2 * t + 1) * q = 2 * H.edgeFinset.card) →
    ∃ (s : ℕ) (H : SimpleGraph (Fin (2 * s))), 0 < s ∧ H.IsRegularOfDegree (2 * t + 1) ∧
      (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 - 2 / ((2 * t + 1 : ℕ) : ℝ) + 1 / (m : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2.H2 := by
  rintro ⟨hhand, hunit⟩ h2 t ht ε hε _
  obtain ⟨m, hm1, _, hdom⟩ := hunit t ε ht hε
  obtain ⟨s, H, hs, hreg, hbig⟩ := h2 t ht m hm1 (fun q G hG => hhand t q G hG)
  exact ⟨2 * s, H, by omega, hreg, hbig.trans hdom⟩

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1
