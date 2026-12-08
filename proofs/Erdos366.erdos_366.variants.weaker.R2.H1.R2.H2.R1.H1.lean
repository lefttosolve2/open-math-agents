/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Erdős #366: the quadratic inverse-trace-3 cofactor step `R2.H1.R2.H2.R1.H1`

Step `Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2.R1.H1` of the reduction
`OMAReductions/R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1.lean`: the quadratic
identity `x₀ ^ 2 = A * B * x₁ * x₂ + 1` forces the cubic norm-`1` unit equation

  `x₀ ^ 3 + A * B ^ 2 * x₁ ^ 3 + A ^ 2 * B * x₂ ^ 3 = 3 * A * B * x₀ * x₁ * x₂ + 1`

for the Reinhart coordinates

  `x₀ = B ^ 2 V ^ 6 + A ^ 2 U ^ 6 + 7 A B U ^ 3 V ^ 3`,
  `x₁ = 3 U V ^ 2 (B V ^ 3 + 2 A U ^ 3)`,
  `x₂ = 3 U ^ 2 V (2 B V ^ 3 + A U ^ 3)`.

The mechanism is the factorisation of the norm form as a twelfth power plus a fourth power:

  `x₀ ^ 2 - A B x₁ x₂ = δ ^ 4`  and
  `x₀ ^ 3 + A B ^ 2 x₁ ^ 3 + A ^ 2 B x₂ ^ 3 - 3 A B x₀ x₁ x₂ = δ ^ 6`,
  where `δ = B V ^ 3 - A U ^ 3`.

Hence the hypothesis gives `δ ^ 4 = 1`, so `δ ^ 2 = 1` (a fourth power of an integer is `1`
only if the square is `1`), and then `δ ^ 6 = δ ^ 4 * δ ^ 2 = 1` gives the cubic identity.
Both identities are proved by `ring` after casting to `ℤ`; the passage back to `ℕ` uses
`Nat.cast_injective`.
-/

namespace OMA.E366FreeStepR2

/-- First Reinhart coordinate. -/
def x0 (A B U V : ℕ) : ℕ := B ^ 2 * V ^ 6 + A ^ 2 * U ^ 6 + 7 * A * B * U ^ 3 * V ^ 3

/-- Second Reinhart coordinate. -/
def x1 (A B U V : ℕ) : ℕ := 3 * U * V ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3)

/-- Third Reinhart coordinate. -/
def x2 (A B U V : ℕ) : ℕ := 3 * U ^ 2 * V * (2 * B * V ^ 3 + A * U ^ 3)

/-- The fourth-power factorisation of the quadratic cofactor. -/
theorem sq_sub_eq_fourth_pow (A B U V : ℕ) :
    ((x0 A B U V : ℕ) : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) * (x1 A B U V : ℕ) * (x2 A B U V : ℕ)
      = ((B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3) ^ 4 := by
  simp only [x0, x1, x2]
  push_cast
  ring

/-- The sixth-power factorisation of the cubic norm form. -/
theorem cubic_sub_eq_sixth_pow (A B U V : ℕ) :
    ((x0 A B U V : ℕ) : ℤ) ^ 3 + (A : ℤ) * (B : ℤ) ^ 2 * (x1 A B U V : ℕ) ^ 3 +
        (A : ℤ) ^ 2 * (B : ℤ) * (x2 A B U V : ℕ) ^ 3 -
        3 * (A : ℤ) * (B : ℤ) * (x0 A B U V : ℕ) * (x1 A B U V : ℕ) * (x2 A B U V : ℕ)
      = ((B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3) ^ 6 := by
  simp only [x0, x1, x2]
  push_cast
  ring

/-- The quadratic cofactor identity forces the cubic norm-`1` unit equation. -/
theorem quad_implies_cubic (A B U V : ℕ)
    (h : x0 A B U V ^ 2 = A * B * x1 A B U V * x2 A B U V + 1) :
    x0 A B U V ^ 3 + A * B ^ 2 * x1 A B U V ^ 3 + A ^ 2 * B * x2 A B U V ^ 3
      = 3 * A * B * x0 A B U V * x1 A B U V * x2 A B U V + 1 := by
  -- cast the hypothesis to `ℤ`
  have hz : ((x0 A B U V : ℕ) : ℤ) ^ 2
      = (A : ℤ) * (B : ℤ) * (x1 A B U V : ℕ) * (x2 A B U V : ℕ) + 1 := by
    have := congrArg (fun m : ℕ => (m : ℤ)) h
    push_cast at this
    linarith
  -- hence `δ ^ 4 = 1` for `δ = B V ^ 3 - A U ^ 3`
  set d : ℤ := (B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3 with hd
  have h4 : d ^ 4 = 1 := by
    have h := sq_sub_eq_fourth_pow A B U V
    rw [← hd] at h
    linarith [h, hz]
  -- so `d ^ 2 = 1`, hence `d ^ 6 = 1`
  have h2 : d ^ 2 = 1 := by
    nlinarith [sq_nonneg d, sq_nonneg (d ^ 2 - 1)]
  have h6 : d ^ 6 = 1 := by
    linear_combination d ^ 2 * h4 + h2
  -- transfer the cubic identity back to `ℕ`
  have hgoal : ((x0 A B U V ^ 3 + A * B ^ 2 * x1 A B U V ^ 3 +
        A ^ 2 * B * x2 A B U V ^ 3 : ℕ) : ℤ)
      = ((3 * A * B * x0 A B U V * x1 A B U V * x2 A B U V + 1 : ℕ) : ℤ) := by
    have := cubic_sub_eq_sixth_pow A B U V
    push_cast
    linarith
  exact Nat.cast_injective hgoal

/-- The reindexed family is the same as the one in the reduction module. -/
theorem quad_implies_cubic_matches_reduction :
    (∀ A B U V : ℕ,
      x0 A B U V ^ 2 = A * B * x1 A B U V * x2 A B U V + 1 →
      x0 A B U V ^ 3 + A * B ^ 2 * x1 A B U V ^ 3 + A ^ 2 * B * x2 A B U V ^ 3
        = 3 * A * B * x0 A B U V * x1 A B U V * x2 A B U V + 1) ↔
    OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1.H1 :=
  Iff.rfl

/-- The open step `variants.weaker.R2.H1.R2.H2.R1.H1`, in the exact form stated by the
reduction module. -/
theorem reduction_H1 : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1.H1 :=
  quad_implies_cubic


end OMA.E366FreeStepR2


/-- The open step `variants.weaker.R2.H1.R2.H2.R1.H1`, in the exact form required by the reduction module. -/
theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1.H1 :=
  OMA.E366FreeStepR2.reduction_H1
