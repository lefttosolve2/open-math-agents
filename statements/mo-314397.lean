import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Counting lattice points in adelic spaces

Source: https://mathoverflow.net/questions/314397

The rational adeles are represented as the product of the real numbers and Mathlib's
restricted product of the $p$-adic fields with respect to their integer subrings. The lattice is the diagonal
image of the integer vectors, and the cutoff uses only the real coordinates. The real
coordinates make the diagonal map injective, so lattice points can be counted in its
preimage of the truncated set.

A sufficient condition uses a measurable fundamental cell for the action of the integer
vectors on the open subgroup of adeles integral at every finite place. The cell contains
the origin and has volume one for the product Haar measure. The full union of cells that
meet both the truncated set and its complement, together with the part of the truncated
set outside that open subgroup, must have volume little-o of the truncated set's volume.
The condition applies to arbitrary measurable sets and every positive dimension. All
boundary comparisons are in extended nonnegative reals, and the truncated volumes are
eventually positive and finite.

The usual half-open real unit cube times the integral finite adeles is an admissible
cell, of product volume one in the usual Haar normalization. The criterion allows other
fundamental cells as well.
-/

noncomputable section

namespace OMA.S_mo_314397

open Set Filter MeasureTheory Asymptotics
open scoped ENNReal RestrictedProduct Topology

abbrev FinitePlace := {p : ℕ // Nat.Prime p}

instance (p : FinitePlace) : Fact (Nat.Prime p.1) := ⟨p.2⟩

abbrev completion (p : FinitePlace) := ℚ_[p.1]
abbrev localIntegers (p : FinitePlace) : Subring (completion p) := PadicInt.subring p.1

abbrev FiniteRatAdele := Πʳ p : FinitePlace, [completion p, localIntegers p]
abbrev RatAdele := ℝ × FiniteRatAdele

instance : MeasurableSpace FiniteRatAdele := borel _
instance : BorelSpace FiniteRatAdele := ⟨rfl⟩

abbrev AdelicSpace (m : ℕ) := Fin m → RatAdele

def integralFinite : Set FiniteRatAdele :=
  {x | ∀ p, x p ∈ localIntegers p}

def integralPart (m : ℕ) : Set (AdelicSpace m) :=
  {x | ∀ i, (x i).2 ∈ integralFinite}

def diagonal {m : ℕ} (z : Fin m → ℤ) : AdelicSpace m :=
  fun i => ((z i : ℝ), (z i : FiniteRatAdele))

def cutoff {m : ℕ} (E : Set (AdelicSpace m)) (B : ℝ) : Set (AdelicSpace m) :=
  E ∩ {x | ∀ i, |(x i).1| ≤ B}

def standardCell : Set RatAdele :=
  Ico (0 : ℝ) 1 ×ˢ integralFinite

def tile {m : ℕ} (F : Set (AdelicSpace m)) (z : Fin m → ℤ) : Set (AdelicSpace m) :=
  (fun x => x - diagonal z) ⁻¹' F

def IsCell {m : ℕ} (F : Set (AdelicSpace m)) : Prop :=
  MeasurableSet F ∧ 0 ∈ F ∧
    (⋃ z, tile F z) = integralPart m ∧
    Pairwise (fun z w => Disjoint (tile F z) (tile F w))

def boundaryRegion {m : ℕ} (F S : Set (AdelicSpace m)) : Set (AdelicSpace m) :=
  (S \ integralPart m) ∪
    {x | ∃ z, x ∈ tile F z ∧ (tile F z ∩ S).Nonempty ∧ (tile F z \ S).Nonempty}

abbrev productHaar (m : ℕ) (μ : Measure RatAdele) : Measure (AdelicSpace m) :=
  Measure.pi (fun _ => μ)

def smallBoundary {m : ℕ} (ν : Measure (AdelicSpace m)) (F E : Set (AdelicSpace m)) : Prop :=
  (∀ᶠ B : ℝ in atTop, 0 < ν (cutoff E B) ∧ ν (cutoff E B) < ∞) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in atTop,
    ν (boundaryRegion F (cutoff E B)) ≤ ENNReal.ofReal ε * ν (cutoff E B)

theorem main :
    (∀ (m : ℕ) (μ : Measure RatAdele) [SigmaFinite μ],
      IsCell (univ.pi (fun _ : Fin m => standardCell)) ∧
        (μ standardCell = 1 →
          productHaar m μ (univ.pi (fun _ : Fin m => standardCell)) = 1)) ∧
    (∀ (m : ℕ) (_ : 1 ≤ m) (μ : Measure RatAdele)
        [μ.IsAddHaarMeasure] [SigmaFinite μ] (E : Set (AdelicSpace m)),
      MeasurableSet E →
      (∃ F : Set (AdelicSpace m), IsCell F ∧
        productHaar m μ F = 1 ∧ smallBoundary (productHaar m μ) F E) →
      (fun B : ℝ => |((diagonal ⁻¹' cutoff E B).ncard : ℝ) -
          (productHaar m μ).real (cutoff E B)|) =o[atTop]
        (fun B : ℝ => (productHaar m μ).real (cutoff E B))) := by
  sorry

end OMA.S_mo_314397
