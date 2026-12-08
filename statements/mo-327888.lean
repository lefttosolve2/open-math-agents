import Mathlib

/-!
# A characterization of nuclear functionals in terms of continuity with respect to some special topologies on $B(X)$?

Source: https://mathoverflow.net/questions/327888
Credit: @bufoproover

Let X be a complex Banach space, let B(X) be its space of bounded complex-linear
endomorphisms, and let X* be its continuous dual. A complex-linear functional
u : B(X) → ℂ is nuclear if there are sequences λₙ ∈ ℂ, xₙ ∈ X, and fₙ ∈ X*,
indexed by the positive integers n = 1, 2, …, such that the series of |λₙ| is
summable, ‖xₙ‖ ≤ 1 and ‖fₙ‖ ≤ 1 for every n, and for every A ∈ B(X) the
series with terms λₙ fₙ(Axₙ) converges to u(A). The norms on the dual are
operator norms.

Equip B(X) with the topology of pointwise convergence in the norm of X, and
denote the resulting space by B_pc(X). A subset T of B_pc(X) is totally bounded
exactly when, for every x ∈ X, the evaluation image {Ax : A ∈ T} is totally
bounded in X. Continuity on T means continuity of the restriction with the
subspace topology from B_pc(X) and the usual topology on ℂ.

The conjecture is that u is nuclear if and only if it is continuous on every
such totally bounded subset T. The source asks whether this holds for arbitrary
Banach spaces, or at least for those with the approximation property. The
statement below is the unrestricted conjecture, with no separate assumption of
operator-norm continuity on u.
-/

namespace OMA.S_mo_327888

def IsNuclear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : (X →L[ℂ] X) →ₗ[ℂ] ℂ) : Prop :=
  ∃ (coeff : ℕ+ → ℂ) (x : ℕ+ → X) (f : ℕ+ → (X →L[ℂ] ℂ)),
    Summable (fun n => ‖coeff n‖) ∧
    (∀ n, ‖x n‖ ≤ 1) ∧
    (∀ n, ‖f n‖ ≤ 1) ∧
    ∀ A : X →L[ℂ] X, HasSum (fun n => coeff n * f n (A (x n))) (u A)

theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (u : (X →L[ℂ] X) →ₗ[ℂ] ℂ),
      IsNuclear u ↔
        ∀ T : Set (PointwiseConvergenceCLM (RingHom.id ℂ) X X),
          (∀ x : X, TotallyBounded
            ((fun A : PointwiseConvergenceCLM (RingHom.id ℂ) X X =>
              (show X →L[ℂ] X from A) x) '' T)) →
          ContinuousOn
            (fun A : PointwiseConvergenceCLM (RingHom.id ℂ) X X =>
              u (show X →L[ℂ] X from A)) T := by
  sorry

end OMA.S_mo_327888
