import Mathlib

/-!
# A projection model of Banach-valued noncommutative L²

Lozio
Source https://mathoverflow.net/questions/505932 by Yinghua Sun.

We address the existence question, in particular the L² case singled
out in the post. Take R to be the finite-trace ideal of a semifinite
von Neumann algebra, τ the real part of its trace, and X an arbitrary
Banach space (use real scalars also for the underlying real space of a
complex Banach space). Only the nonunital star ring laws, positivity
and cyclicity are needed. The projections used have finite positive
trace. Different orthogonal families need not commute with each other.

For each family Q of disjoint projections record the X-valued integrals
on its cells divided by the square roots of their traces. Use the
supremum of the ℓ² norms of all these records. The desired space is the
closed linear span of the records of p ⊗ x. The theorem proves that
this prescription works, gives the exact Bochner norm on every disjoint
simple sum, and gives bounded strong integrals on every finite projection.
The full integral is the case of the identity in a finite algebra.

In the commutative case τ(qp) is the measure of the intersection.
Any finite sum then refines to a disjoint sum, and finite-measure simple
functions are dense in Bochner L². Thus the norm and integration formulas
identify the completion with Bochner L². No operator-space structure on X
or noncommutative Fubini assertion is required.
-/

namespace OMA.S_mo_505932

universe u v
variable {R : Type u} [NonUnitalRing R] [StarRing R]

structure Cell (τ : R →+ ℝ) where
  val : R
  adj : star val = val
  idem : val * val = val
  pos : 0 < τ val

structure Family (τ : R →+ ℝ) where
  n : ℕ
  p : Fin n → Cell τ
  disjoint : ∀ i j, i ≠ j → (p i).val * (p j).val = 0

def single {τ : R →+ ℝ} (p : Cell τ) : Family τ :=
  ⟨1,fun _ => p,fun i j h => (h (Subsingleton.elim i j)).elim⟩

abbrev Row {τ : R →+ ℝ} (X : Type v) (Q : Family τ) :=
  PiLp 2 (fun _ : Fin Q.n => X)

abbrev Records (τ : R →+ ℝ) (X : Type v) [NormedAddCommGroup X] :=
  ↥(lp (Row (τ := τ) X) ⊤)

noncomputable def model {τ : R →+ ℝ} {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : Cell τ → X →L[ℝ] Records τ X) : Submodule ℝ (Records τ X) :=
  (Submodule.span ℝ {z | ∃ (p : Cell τ) (x : X), e p x = z}).topologicalClosure

theorem main : ∀ (R : Type u) [NonUnitalRing R] [StarRing R] (τ : R →+ ℝ),
    (∀ a, 0 ≤ τ (star a * a)) → (∀ a b, τ (a*b) = τ (b*a)) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    ∃ (e : Cell τ → X →L[ℝ] Records τ X) (I : Cell τ → Records τ X →L[ℝ] X),
      CompleteSpace ↥(model e) ∧
      (∀ p x Q j, (e p x) Q j = (τ ((Q.p j).val * p.val) /
        Real.sqrt (τ (Q.p j).val)) • x) ∧
      (∀ (P : Family τ) (x : Fin P.n → X),
        ‖∑ i, e (P.p i) (x i)‖ ^ 2 = ∑ i, τ (P.p i).val * ‖x i‖ ^ 2) ∧
      (∀ q z, ‖I q z‖ ≤ Real.sqrt (τ q.val) * ‖z‖) ∧
      (∀ q p x, I q (e p x) = τ (q.val * p.val) • x) ∧
      (∀ z ∈ model e, ∀ (Q : Family τ) (j : Fin Q.n),
        I (Q.p j) z = Real.sqrt (τ (Q.p j).val) • z Q j) ∧
      (∀ z ∈ model e, ∀ p q r : Cell τ, r.val = p.val + q.val →
        I r z = I p z + I q z) := by
  sorry

end OMA.S_mo_505932
