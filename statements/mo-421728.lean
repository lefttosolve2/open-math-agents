import Mathlib

namespace OMA.S_mo_421728

open scoped PowerSeries PowerSeries.WithPiTopology LaurentSeries
open Matrix

instance (p : ℕ) : TopologicalSpace (ZMod p) := ⊥
instance (p : ℕ) : DiscreteTopology (ZMod p) := ⟨rfl⟩

abbrev Integers (p : ℕ) := PowerSeries (ZMod p)
abbrev Field (p : ℕ) := LaurentSeries (ZMod p)
abbrev CompactOpen (p : ℕ) := SpecialLinearGroup (Fin 2) (Integers p)
abbrev MatrixSpace (p : ℕ) := Matrix (Fin 2) (Fin 2) (Field p)

noncomputable def embed (p : ℕ) (g : CompactOpen p) : MatrixSpace p :=
  (algebraMap (Integers p) (Field p)).mapMatrix g.val

-- MathOverflow 421728 asks if continuous H¹ vanishes for sufficiently large
-- residue characteristic, in particular for the adjoint representation.
-- Here K = SL₂(F_p[[t]]) acts by conjugation on sl₂(F_p((t))).
-- A continuous trace-zero cocycle outside the coboundaries answers no.
theorem main :
    ∀ p : ℕ, ∀ [Fact p.Prime], 2 < p →
      ∃ c : CompactOpen p → MatrixSpace p, Continuous c ∧
        (∀ g, (c g).trace = 0) ∧
        (∀ g h, c (g * h) = c g + embed p g * c h * embed p g⁻¹) ∧
        ∀ a : MatrixSpace p, a.trace = 0 →
          ¬ ∀ g, c g = embed p g * a * embed p g⁻¹ - a := by
  sorry

end OMA.S_mo_421728
