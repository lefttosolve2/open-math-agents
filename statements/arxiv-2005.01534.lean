import Mathlib

/-!
# Symmetry and base locus of the quartic pencil for Fano family 1.1

Ivan Cheltsov and Victor Przyjalkowski, *Fibers over infinity of Landau-Ginzburg models*,
Section 2, the symmetry and base-locus identities for family 1.1
in the proof of Proposition 2.1.
https://arxiv.org/abs/2005.01534

In homogeneous coordinates x, y, z, t, each quartic in the pencil is invariant
under interchanging y and z. The base locus, described on nonzero homogeneous
representatives, is the union of the three lines cut out by x and one other coordinate.
-/

namespace OMA.S_arxiv_2005_01534

def pencil (a b x y z t : ℂ) : ℂ :=
  a * x ^ 4 - b * (y * z * (x * t - x * y - x * z - t ^ 2))

theorem main :
    (∀ a b x y z t : ℂ, pencil a b x y z t = pencil a b x z y t) ∧
      ∀ x y z t : ℂ, (x, y, z, t) ≠ 0 →
        ((∀ a b : ℂ, pencil a b x y z t = 0) ↔
          (x = 0 ∧ y = 0) ∨ (x = 0 ∧ z = 0) ∨ (x = 0 ∧ t = 0)) := by
  sorry

end OMA.S_arxiv_2005_01534
