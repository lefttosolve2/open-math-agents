import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
Splits the deficit-three step `Erdos1160.erdos_1160.R1.H2.R1.H2.R1.H1`
(`g (5 * 2^(m-3)) ≤ g (2^(m-1))` and `g (7 * 2^(m-3)) ≤ g (2^(m-1))` for all `m ≥ 5`)
into the two small base levels and the remaining range:

* `H1`: `m = 5` (`g 20 ≤ g 16 ∧ g 28 ≤ g 16`);
* `H2`: `m = 6` (`g 40 ≤ g 32 ∧ g 56 ≤ g 32`);
* `H3`: `m ≥ 7` (`g (5 * 2^(m-3)) ≤ g (2^(m-1)) ∧ g (7 * 2^(m-3)) ≤ g (2^(m-1))`).
-/

open Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R1

/-- Base case `m = 5`: `g 20 ≤ g 16` and `g 28 ≤ g 16`. -/
def H1 : Prop :=
  g 20 ≤ g 16 ∧ g 28 ≤ g 16

/-- Base case `m = 6`: `g 40 ≤ g 32` and `g 56 ≤ g 32`. -/
def H2 : Prop :=
  g 40 ≤ g 32 ∧ g 56 ≤ g 32

/-- Remaining range `m ≥ 7`. -/
def H3 : Prop :=
  ∀ m : ℕ, 7 ≤ m →
    g (5 * 2 ^ (m - 3)) ≤ g (2 ^ (m - 1)) ∧
    g (7 * 2 ^ (m - 3)) ≤ g (2 ^ (m - 1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 m hm
  by_cases hm7 : 7 ≤ m
  · exact h3 m hm7
  · interval_cases m
    · exact h1
    · exact h2

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R1
