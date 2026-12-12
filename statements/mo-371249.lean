import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exact joint residue law for spectra in a completed group ring

Source: https://mathoverflow.net/questions/371249
Credit: question by Asvin, answer and formalization by @siddsg7.

An asymptotic statistic of the sets S_n in the question turns out to
have no transient at all. For every simultaneous choice of levels and
every event on sets of residue classes, its probability is a finite
count using only the first quotient. In particular one can test any
collection of hits and misses of open unit balls in the algebraic
closure, even simultaneously at infinitely many levels.

Use H = PGL₂(𝔽_p) and G_i = PGL₂(ℤ/p^i) for i ≥ 1. The kernels are
p-groups since each successive congruence layer is the additive group
of 2-by-2 matrices modulo scalars (multiply 1+p^j A modulo p^(j+1)).
For the procyclic example one can take H trivial. Then every eigenvalue
at every level has the same residue, the uniform random augmentation.

Take R to be the ring of integers in an algebraic closure of ℚ_p, K its
residue field and ρ the residue map. The displayed factorization just
lists the actual eigenvalues with multiplicities, which are integral
because the matrix has integral entries. The sets forget multiplicity
as in the question. The compatibility condition is coefficient summation
on each fiber followed by reduction. The uniformity assumption is just
the projection of additive Haar measure to 𝔽_p[H]. No independence
between levels is presumed. This law concerns the full sets modulo the
maximal ideal, leaving finer p-adic digits unrestricted.
-/

namespace OMA.S_mo_371249
open Polynomial
noncomputable section

def regular {A G : Type} [CommRing A] [Group G] (a : G → A) : Matrix G G A :=
  Matrix.of fun x y => a (x * y⁻¹)

def push {G H K : Type} [Group G] [Group H] [Fintype G] [DecidableEq H]
    [Field K] (f : G →* H) (a : G → K) (h : H) : K :=
  ∑ x : G with f x = h, a x

def Claim : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [Field K] [Algebra (ZMod p) K]
    (ρ : R →+* K) (H : Type) [Group H] [Fintype H] [DecidableEq H]
    (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (G i)] (f : ∀ i, G i →* H)
    (_ : ∀ i, Function.Surjective (f i)) (_ : ∀ i, IsPGroup p (f i).ker)
    (Ω : Type) (P : Set Ω → ℝ) (b : Ω → H → ZMod p)
    (_ : ∀ U : Set (H → ZMod p), P (b ⁻¹' U) = (Nat.card U : ℝ) / p ^ Fintype.card H)
    (a vals : Ω → ∀ i, G i → R)
    (_ : ∀ ω i, push (f i) (ρ ∘ a ω i) = algebraMap (ZMod p) K ∘ b ω)
    (_ : ∀ ω i, (regular (a ω i)).charpoly = ∏ g, (X - C (vals ω i g))),
    let T := fun ω i => Set.range (ρ ∘ vals ω i)
    let B := fun c : H → ZMod p => spectrum K (regular (algebraMap (ZMod p) K ∘ c))
    (∀ ω i, T ω i = B (b ω)) ∧
    ∀ U : Set (I → Set K), P (T ⁻¹' U) =
      (Nat.card {c : H → ZMod p // (fun _ : I => B c) ∈ U} : ℝ) / p ^ Fintype.card H

theorem main : Claim := by
  sorry
end
end OMA.S_mo_371249
