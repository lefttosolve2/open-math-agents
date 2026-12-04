import FormalConjectures.Wikipedia.BorsukConjecture

-- Reduction Borsuk.borsuk_conjecture.four.R1 of 4D Borsuk's Conjecture (Erdős Problem 505)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Translation & Unit-Diameter (`0 ∈ s`, `ediam s = 1`) Normalization of 4D Borsuk's Conjecture

Reduces `Borsuk.borsuk_conjecture.four` (`BorsukConjecture 4`) to:
1. `H1`: **Affine Similarity Invariance of `HasBorsukCover 5`** — for every bounded nontrivial
   `s : Set (ℝ^4)`, there exist `v : ℝ^4` and `r : ℝ` (`0 < r`) such that the normalized set
   `t := (fun x => r • (x - v)) '' s` satisfies `0 ∈ t`, `Metric.ediam t = 1`, and
   `HasBorsukCover 5 t → HasBorsukCover 5 s`.
2. `H2`: **Unit-Diameter Origin-Anchored Core in `ℝ⁴`** — every `t : Set (ℝ^4)` with `0 ∈ t`
   and `Metric.ediam t = 1` admits a 5-part Borsuk cover `HasBorsukCover 5 t`.
-/

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1

open Borsuk Bornology Metric
open scoped EuclideanGeometry

/-- Translation & positive-scaling normalization to `0 ∈ t` and `ediam t = 1` in `ℝ⁴`. -/
def H1 : Prop :=
  ∀ s : Set (ℝ^4), IsBounded s → s.Nontrivial →
    ∃ t : Set (ℝ^4), (0 : ℝ^4) ∈ t ∧ ediam t = 1 ∧ (HasBorsukCover 5 t → HasBorsukCover 5 s)

/-- Unit-diameter, origin-anchored 4D Borsuk core. -/
def H2 : Prop :=
  ∀ t : Set (ℝ^4), (0 : ℝ^4) ∈ t → ediam t = 1 → HasBorsukCover 5 t

theorem main : H1 → H2 → type_of% @Borsuk.borsuk_conjecture.four := by
  intro hnorm hcore s hbd hnt
  obtain ⟨t, h0, hdiam, himp⟩ := hnorm s hbd hnt
  exact himp (hcore t h0 hdiam)

end OMA.R_Borsuk_borsuk_conjecture_four_R1
