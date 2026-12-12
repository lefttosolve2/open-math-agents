import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H1_R1
import Mathlib

/-!
# Canonical `undelimit` Reconstruction & Linear Output-Length Bound (`NP_ne_coNP.R1.H1.R1.H2.R1`)

We deepen `OMA.R_ComplexityTheory_NP_ne_coNP_R1_H1_R1.H2` (polynomial-time computability of the
delimited conditional witness selector `z ↦ match undelimit z with | none => a | some (x, w) => if Q (x, w) then x else a`)
by establishing the exact algebraic/length invariants of `BitstringEncoding.undelimit`:

1. **Exact `undelimit` Reconstruction & Linear Output Bound (`H1`)**:
   - **(Exact Reconstruction & Length Conservation)**: whenever `undelimit z = some (x, w)`,
     one has `z = delimit x ++ w` and `z.length = 2 * x.length + 1 + w.length`;
   - **(Linear Output-Length Ceiling)**: for every `Q : List Bool × List Bool → Bool`, `a : List Bool`,
     and `z : List Bool`, the delimited conditional selector satisfies
     `(match undelimit z with | none => a | some (x, w) => if Q (x, w) = true then x else a).length ≤ z.length + a.length`.
2. **Length-Bounded Delimited Selector Core (`H2`)**: supplies the exact `undelimit`
   reconstruction identity, length conservation, and linear output-length ceiling directly to
   the remaining `FinTM2` polytime construction.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H1_R1_H2_R1

open ComplexityTheory BitstringEncoding

/-- Exact `undelimit` reconstruction (`z = delimit x ++ w`), length conservation
(`z.length = 2 * x.length + 1 + w.length`), and linear output-length ceiling for the selector. -/
def H1 : Prop :=
  (∀ z x w : List Bool, undelimit z = some (x, w) →
    z = delimit x ++ w ∧ z.length = 2 * x.length + 1 + w.length) ∧
  (∀ (Q : List Bool × List Bool → Bool) (a z : List Bool),
    (match undelimit z with
      | none => a
      | some (x, w) => if Q (x, w) = true then x else a).length ≤ z.length + a.length)

/-- Delimited conditional witness selector core equipped with exact `undelimit` reconstruction
and linear output-length bounds. -/
def H2 : Prop :=
  ∀ (Q : List Bool × List Bool → Bool) (a : List Bool),
    IsPolyTime Q →
    (∃ x w : List Bool, Q (x, w) = true ∧ x ≠ a) →
    (∀ z x w : List Bool, undelimit z = some (x, w) →
      z = delimit x ++ w ∧ z.length = 2 * x.length + 1 + w.length) →
    (∀ z : List Bool,
      (match undelimit z with
        | none => a
        | some (x, w) => if Q (x, w) = true then x else a).length ≤ z.length + a.length) →
    IsPolyTime (fun z : List Bool =>
      match undelimit z with
      | none => a
      | some (x, w) => if Q (x, w) = true then x else a)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H1_R1.H2 := by
  rintro ⟨hrec, hlen⟩ h2 Q a hQ hne
  exact h2 Q a hQ hne hrec (hlen Q a)

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H1_R1_H2_R1
