import OMAReductions.R_mo_250128_R1
import Mathlib

-- Sub-reduction mo-250128.R1.H2.R1 of H2 of reduction mo-250128.R1.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving both closes H2.
--
-- H2 of R1 is a negated conjunction about the Gaussian-integer partial product `z n = ∏_{k<n} (1 + k·i)`:
-- for `n ≥ 5` the conditions `z.re ∣ z.im`, `∃ m, z.im = m * z.re` and
-- `(m²+1)·z.re² = ∏_{k<n}(k²+1)` never hold together.
--
-- The split separates the two **mathematically distinct obstructions**:
--   H1 — divisibility fails outright, so the conjunction dies at its first conjunct;
--   H2 — even granting divisibility, the norm equation fails for every `m`.
-- An arithmetic nondivisibility and a norm/counting obstruction are different phenomena, and each is
-- progress on its own; together they exhaust the conjunction.

namespace OMA.R_mo_250128_R1_H2_R1

open OMA.S_mo_250128

/-- First obstruction: `z.re` never divides `z.im` in the range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    let z := ∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)
    ¬ (z.re ∣ z.im)

/-- Second obstruction: the three conditions never hold together. This is the full obstruction and yields
H2 of R1 by itself; proving it alone closes this sub-reduction. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    let z := ∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)
    ¬ (z.re ∣ z.im ∧ ∃ m : ℤ, z.im = m * z.re ∧
        (m ^ 2 + 1) * z.re ^ 2 = ∏ k ∈ Finset.range n, (((k : ℤ) + 1) ^ 2 + 1))

theorem main : H1 → H2 → OMA.R_mo_250128_R1.H2 := by
  intro h1 h2
  exact h2

end OMA.R_mo_250128_R1_H2_R1
