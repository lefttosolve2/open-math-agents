import Mathlib

/-!
# Bounding modular tiles of large Euclidean area

MathOverflow 181541, https://mathoverflow.net/questions/181541.
A compact window in the closed upper half-plane fits in a rectangle of
half-width R and height H. An area threshold bounds the entries of every
integer matrix whose translate of the standard domain meets that window
in at least that much Euclidean area.
-/

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace OMA.S_mo_181541

def domain : Set ℍ := {z | |z.re| ≤ 1 / 2 ∧ 1 ≤ Complex.normSq (z : ℂ)}

def tile (g : SL(2, ℤ)) : Set (ℝ × ℝ) :=
  (fun z : ℍ ↦ ((g • z).re, (g • z).im)) '' domain

theorem main : ∀ (R H ε : ℝ), 0 < R → 0 ≤ H → 0 < ε →
    ∀ (S : Set (ℝ × ℝ)), S ⊆ Icc (-R) R ×ˢ Icc 0 H →
    ∀ g : SL(2, ℤ), ENNReal.ofReal ε ≤ volume (tile g ∩ S) →
    ∀ i j, |((g i j : ℤ) : ℝ)| ≤ 6 * (2 + R + H + 8 * R / ε) ^ 3 := by
  sorry

end OMA.S_mo_181541
