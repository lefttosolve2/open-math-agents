import Mathlib

/-!
# A closed connected Riemannian manifold with nonabelian components of its isometry group

Source: https://mathoverflow.net/questions/324080
Credit: @treybeathard-jpg

The example is a three-torus carrying the periodic conformal metric specified below. The
main theorem gives its full isometry group, the compact-open topology, and the exact
composition law. The identity component is a circle and the component group is the
permutation group on three symbols. The last clause rules out a product with that
permutation group even as an abstract group, so in particular as a Lie group.

We present the metric on the universal cover of the standard smooth torus
`(ℝ/ℤ)^3`. The coordinates describe a flat product of a plane with a line before changing
to the twisted lattice basis. Its two plane generators have height 1/3 and its vertical
generator has height 1. The metric of interest multiplies this flat metric by
`exp(2 * potential x)`.

A Riemannian isometry of this quotient lifts to a C¹ diffeomorphism of ℝ³: lift its
composition with the universal covering projection, and lift the inverse with matching
basepoints. Uniqueness of lifts then makes the lifted maps inverse. Local covering charts
give differentiability and preservation of the lifted metric. Conjugating deck
translations by the lift produces an automorphism of ℤ³, whose real-linear extension is
the map A in `PreservesMetric`. Conversely, that deck-equivariance lets the lift and its
inverse descend, and preservation of tangent lengths gives preservation of the metric
by polarization. This gives the usual Riemannian isometries as precisely the elements of
`TorusIsometry`, topologized as a subspace of the continuous maps of the compact torus.
The deck translations act trivially on the quotient, as expected.
-/

namespace OMA.S_mo_324080

abbrev E := EuclideanSpace ℝ (Fin 3)

def deck (k : Fin 3 → ℤ) : E := WithLp.toLp 2 (fun i => (k i : ℝ))

def lattice : Set E := Set.range deck

def cube : Set E := {v | ∀ i, v i ∈ Set.Ico (0 : ℝ) 1}


noncomputable def wave : Fin 3 → E →ₗ[ℝ] ℝ := ![EuclideanSpace.projₗ 0,
  EuclideanSpace.projₗ 1 - EuclideanSpace.projₗ 0, -EuclideanSpace.projₗ 1]

noncomputable def height : E →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 2 +
  (1 / 3 : ℝ) • (EuclideanSpace.projₗ 0 + EuclideanSpace.projₗ 1)

noncomputable def potential (x : E) : ℝ := ∑ i, Real.sin (2 * Real.pi * wave i x)

def spin (σ : Equiv.Perm (Fin 3)) : ℤ := σ.sign

noncomputable def pack (a b c : ℝ) : E := WithLp.toLp 2 ![a,b,c]

noncomputable def model (σ : Equiv.Perm (Fin 3)) (t : ℝ) (x : E) : E :=
  let a := wave (σ.symm 0) x
  let b := -(wave (σ.symm 2) x)
  pack a b ((spin σ : ℝ) * height x + t - (a + b) / 3)


abbrev Torus := UnitAddTorus (Fin 3)

def proj (x : E) : Torus := fun i => (x i : AddCircle (1 : ℝ))

/-- The cover has the conformal metric with length of tangent vector v at x equal to
exp(potential x) times the flat norm of B v. Both ways of writing the flat norm agree. -/
def FlatCoordinates (B : E ≃L[ℝ] E) : Prop :=
  ∀ x, ‖B x‖ ^ 2 = (∑ i, (wave i x) ^ 2) + (height x) ^ 2

/-- A lift of an isometry of the torus with its explicit periodic Riemannian metric. -/
def PreservesMetric (B : E ≃L[ℝ] E) (F : E ≃ E) : Prop :=
  ContDiff ℝ 1 F ∧ ContDiff ℝ 1 F.symm ∧
    (∃ A : E ≃L[ℝ] E, (∀ k, k ∈ lattice ↔ A k ∈ lattice) ∧
      ∀ (x : E) (k : Fin 3 → ℤ), F (x + deck k) = F x + A (deck k)) ∧
    ∀ x v, Real.exp (potential (F x)) * ‖B (fderiv ℝ F x v)‖ =
      Real.exp (potential x) * ‖B v‖

/-- Full isometries, represented by their continuous maps of the actual quotient torus.
The subspace topology is the compact-open topology. -/
abbrev TorusIsometry (B : E ≃L[ℝ] E) :=
  {f : C(Torus, Torus) //
    ∃ F : E ≃ E, PreservesMetric B F ∧ ∀ x, f (proj x) = proj (F x)}

/-- The permutation group carries the discrete topology. -/
local instance : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- For the displayed periodic metric the full isometry group, with the compact-open topology
and composition, is the circle semidirect product by the sign action of S₃. In particular
there are exactly six connected components, each a circle. No product with S₃ is possible
even for the abstract group of isometries. -/
theorem main :
    ∃ B : E ≃L[ℝ] E, FlatCoordinates B ∧
      ∃ ψ : (AddCircle (1 : ℝ) × Equiv.Perm (Fin 3)) ≃ₜ TorusIsometry B,
        (∀ (σ : Equiv.Perm (Fin 3)) (t : ℝ) (x : E),
          (ψ ((t : AddCircle (1 : ℝ)), σ)).1 (proj x) = proj (model σ t x)) ∧
        (∀ a b : AddCircle (1 : ℝ) × Equiv.Perm (Fin 3), ∀ x : Torus,
          (ψ (a.1 + spin a.2 • b.1, a.2 * b.2)).1 x = (ψ a).1 ((ψ b).1 x)) ∧
        ∀ (H : Type*) [Group H],
          ¬ ∃ e : (H × Equiv.Perm (Fin 3)) ≃ TorusIsometry B,
            ∀ a b x, (e (a * b)).1 x = (e a).1 ((e b).1 x)
 := by
  sorry

end OMA.S_mo_324080
