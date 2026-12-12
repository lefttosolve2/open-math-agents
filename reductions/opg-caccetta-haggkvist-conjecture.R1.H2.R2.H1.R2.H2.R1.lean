import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2
import Mathlib

/-!
# Step `opg-caccetta-haggkvist…H1.R2.H2.R1`: split the two positive-solution claims

`H2` of that reduction is a **conclusion-conjunction** with four parts:

    ∃ x y : I → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ M *ᵥ x = 1 ∧ Mᵀ *ᵥ y = 1

for a unit matrix `M` over `ℝ` whose inverse has nonnegative entries. The natural grouping is by which linear system
each vector solves:

* `H1` — **the `x` part**: `∃ x, (∀ i, 0 < x i) ∧ M *ᵥ x = 1`. This asserts that the system `M x = 1` has a
  strictly positive solution — a statement only about `M`.
* `H2` — **the `y` part**: `∃ y, (∀ i, 0 < y i) ∧ Mᵀ *ᵥ y = 1`. This asserts the same for the **transposed**
  system `Mᵀ y = 1` — a statement about `Mᵀ`, i.e. about the column structure rather than the row structure.

The two are independent obligations: positivity of the solution set of `M x = 1` and of `Mᵀ y = 1` are separate
questions, and neither the hypothesis `IsUnit M` nor the nonnegativity of `M⁻¹` gives one from the other without an
argument. Splitting this way also matches the structure of the underlying theorem (Fiedler–Pták / the
Caccetta–Häggkvist fractional relaxation), where the primal and dual positive solutions are established separately.

`main` is the nested pair constructor after the quantifiers, and uses both halves — no conjunct is decorative.
-/

-- Reduction opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H2.R1 of step
-- opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H2
-- Credit: @thread3d

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H2_R1

open scoped Matrix

/-- The positive solution of the primal system `M x = 1`. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ),
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) →
      ∃ x : I → ℝ, (∀ i, 0 < x i) ∧ M *ᵥ x = (fun _ => 1)

/-- The positive solution of the transposed system `Mᵀ y = 1`. -/
def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ),
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) →
      ∃ y : I → ℝ, (∀ i, 0 < y i) ∧ M.transpose *ᵥ y = (fun _ => 1)

theorem main : H1 → H2 →
    OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2 I _ _ _ M hunit hpos
  obtain ⟨x, hx, hMx⟩ := h1 I M hunit hpos
  obtain ⟨y, hy, hMy⟩ := h2 I M hunit hpos
  exact ⟨x, y, hx, hy, hMx, hMy⟩

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H2_R1
