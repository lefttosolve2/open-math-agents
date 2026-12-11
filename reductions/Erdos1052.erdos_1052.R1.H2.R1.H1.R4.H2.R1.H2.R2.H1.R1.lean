import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2
import Mathlib

/-!
# Step `Erdos1052…H2.R2.H1.R1`: split the conclusion into evenness and the divisibility

`H1` of that reduction ends in a **conclusion-conjunction**:

    ∀ n, IsUnitaryPerfect n →
      0 < n.factorization 2  ∧  2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

The conjunction is in the conclusion (after the hypothesis), so it splits into the two facts, which are independent
obligations:

* `H1` — `0 < n.factorization 2`: the unitary-perfect number is **even** (the `2`-adic valuation is positive). This
  is a structural fact about the class, provable without any divisibility argument.
* `H2` — `2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2`: the Fermat-type divisibility relating the odd
  part of `n` to `2^v + 1`. This is the arithmetic content, and it presupposes nothing about the class beyond the
  hypothesis.

Neither implies the other: a number can be even with no such divisibility, and the divisibility statement is
formulated so that it makes sense (and could hold) regardless of whether `n` is even. `main` is the pair
constructor, which uses both halves — neither is decorative.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2.R2.H1.R1 of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2.R2.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2_H1_R1

open Erdos1052

/-- Evenness of a unitary-perfect number. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n.factorization 2

/-- The Fermat-type divisibility for the odd part. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2.H1 := by
  intro h1 h2 n huni
  exact ⟨h1 n huni, h2 n huni⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2_H1_R1
