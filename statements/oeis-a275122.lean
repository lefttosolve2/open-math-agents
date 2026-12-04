import Mathlib

/-!
# A275122: Pascal's hexagonal pyramid, read by slices, with each slice read by rows.

Source: https://oeis.org/A275122
Credit: @bufoproover

Odd terms in layer x, where x is 1 less than a power of 2, form a hexaflake (conjectured).

Layer 0 consists of the apex, with value 1. In layer n the sites are the integer
pairs (a, b) for which a, b, and a + b all lie between -n and n, inclusive.
Use the planar coordinates (a + b/2, √3 b/2), so rows have constant b and
entries within a row are read in increasing a. Each entry is the sum from the
same site and its six nearest neighbors in the preceding layer, with missing
entries counted as zero. The recurrence is evaluated modulo 2 to select the
odd entries. The layers in the conjecture are x = 2^k - 1 for all
nonnegative integers k, including k = 0.

A hexaflake here means the center pattern at some finite stage of the
seven-copy construction: stage 0 has one center, and each step replaces
each hexagon by one hexagon at its center and six toward its corners, each
at one third the scale and with the same orientation. In lattice units
rescaled at each stage, the new centers are 3p + d, where p is a preceding
center and d is zero or one of the six nearest-neighbor offsets. To form a
hexaflake, the odd sites must be exactly the image of such a center set
under a Euclidean similarity, allowing reflection as well as rotation,
translation, and positive scaling.
-/

namespace OMA.S_oeis_a275122

def offsets : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

def layerParity : ℕ → (ℤ × ℤ) → ZMod 2
  | 0, p => if p = (0, 0) then 1 else 0
  | n + 1, p => offsets.sum (fun d => layerParity n (p - d))

noncomputable def oddSites (n : ℕ) : Finset (ℤ × ℤ) :=
  let b := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (b.product b).filter (fun p => p.1 + p.2 ∈ b ∧ layerParity n p = 1)

def hexaflakeStage : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | m + 1 =>
      (hexaflakeStage m).biUnion (fun p =>
        offsets.image (fun d => (3 : ℕ) • p + d))

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def latticePoint (p : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 ![(p.1 : ℝ) + (p.2 : ℝ) / 2, Real.sqrt 3 * (p.2 : ℝ) / 2]

theorem main :
    ∀ k : ℕ, ∃ m : ℕ, ∃ f : DilationEquiv Plane Plane,
      Set.image (fun p => f (latticePoint p)) (hexaflakeStage m : Set (ℤ × ℤ)) =
        Set.image latticePoint (oddSites (2 ^ k - 1) : Set (ℤ × ℤ)) := by
  sorry

end OMA.S_oeis_a275122
