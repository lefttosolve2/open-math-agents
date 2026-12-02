import Mathlib

/-!
# The spectrum of the block product depends on the relative eigenspaces

Source: https://mathoverflow.net/questions/220018
Credit: @marcusbuffett
-/

namespace OMA.S_mo_220018

open Matrix Polynomial

noncomputable section

abbrev Square (ι : Type) := Matrix ι ι ℝ

def reduced {ι : Type} [Fintype ι] [DecidableEq ι] (G D : Square ι) : Square ι :=
  G * D + (1 - G) * (1 - D)

def product {ι : Type} [Fintype ι] [DecidableEq ι] (G D : Square ι) : Square (ι ⊕ ι) :=
  fromRows D (1-D) * fromCols G (1-G)

/-- The original block construction for `c = 1`. The coordinates
of `x` are the one-dimensional vectors in the question. -/
def scalarBlocks (κ : ℝ) (x : Fin 2 → ℝ) : Square (Fin 2) :=
  diagonal fun j => if κ < |x j| then 1 else 0

/-- The smaller product gives all nonstructural eigenvalues. The spectrum
of `G` alone, even with the same threshold and vectors, cannot determine
them: two complementary rank-one projections yield different spectra. -/
theorem main :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G D : Square ι),
      (product G D).charpoly = X^(Fintype.card ι) * (reduced G D).charpoly) ∧
    (∃ (κ : ℝ) (x : Fin 2 → ℝ) (G H : Square (Fin 2)),
      0 < κ ∧ (∀ j, |x j| ≠ κ) ∧
      G.PosSemidef ∧ (1-G).PosSemidef ∧ H.PosSemidef ∧ (1-H).PosSemidef ∧
      G.charpoly = H.charpoly ∧
      (product G (scalarBlocks κ x)).charpoly ≠
        (product H (scalarBlocks κ x)).charpoly) := by
  sorry

end
end OMA.S_mo_220018
