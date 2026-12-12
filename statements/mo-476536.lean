import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A generation criterion for random evolutions with unbounded environment

Source https://mathoverflow.net/questions/476536 (Gabriel).
Argument and formalization by @siddsg7.

Use compact metric state spaces and conservative Feller processes.
"Generates" on a test domain means the closure generates. We use
the equivalent Hille-Yosida formulation, J. Swart, A Course in
Interacting Particle Systems, Theorem 4.8 and Lemma 4.7:
https://staff.utia.cas.cz/swart/lecture_notes/partic24_10_14.pdf
We take constants in the domain and verify the range test for ALL
positive parameters. On this product core the only test beyond the
individual maximum principles, constants and density is dense range.

Here is a sufficient answer with arbitrary Feller environment B, even
unbounded and on uncountable Y. Assume A_y have a common total family
of continuous real eigenmodes e_i with eigenvalues −a_i(y), where each
a_i is continuous and nonnegative. No uniform bound over i, smallness,
B-domain regularity of the rates, or relative bound is needed. For
example take the circle Laplacian at continuous positive variable speed
and use its sine and cosine modes. The densities in the statement hold
by Stone-Weierstrass and density of D(B) for the usual tensor domain.

The slices encode exactly the operator in the question. The maximum
principle and the shifted resolvent with its sup norm estimate are
standard individual generator properties. We solve every tensor
resolvent equation, including a nonconstant killing potential, by a
strict contraction with ratio ‖a_i‖/(λ+‖a_i‖).
-/

namespace OMA.S_mo_476536

open Set

noncomputable section

variable {X Y : Type} [MetricSpace X] [CompactSpace X]
  [MetricSpace Y] [CompactSpace Y]

def MaxPrinciple {D : Submodule ℝ C(X,ℝ)} (A : D →ₗ[ℝ] C(X,ℝ)) : Prop :=
  ∀ f : D, ∀ x, 0 ≤ f.val x → (∀ z, f.val z ≤ f.val x) → A f x ≤ 0

def Resolvents {D : Submodule ℝ C(Y,ℝ)} (B : D →ₗ[ℝ] C(Y,ℝ)) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ R : C(Y,ℝ) → D,
    (∀ h y, s * (R h).val y - B (R h) y = h y) ∧
    ∀ g h, s * ‖(R g).val - (R h).val‖ ≤ ‖g - h‖

def tensor (e : C(X,ℝ)) (g : C(Y,ℝ)) : C(X × Y,ℝ) :=
  ⟨fun z => e z.1 * g z.2, by fun_prop⟩

def Generates {D : Submodule ℝ C(X,ℝ)} (L : D →ₗ[ℝ] C(X,ℝ)) : Prop :=
  (∃ f : D, f.val = 1 ∧ L f = 0) ∧ MaxPrinciple L ∧
    Dense (D : Set C(X,ℝ)) ∧ ∀ r : ℝ, 0 < r →
      Dense (((r • D.subtype - L).range) : Set C(X,ℝ))

def Claim : Prop :=
  ∀ {X Y I : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (U : Submodule ℝ C(X,ℝ)) (V : Submodule ℝ C(Y,ℝ))
    (D : Submodule ℝ C(X × Y,ℝ))
    (A : Y → U →ₗ[ℝ] C(X,ℝ)) (B : V →ₗ[ℝ] C(Y,ℝ))
    (L : D →ₗ[ℝ] C(X × Y,ℝ)),
    (∀ y, MaxPrinciple (A y)) → MaxPrinciple B → Resolvents B →
    (∃ f : U, f.val = 1 ∧ ∀ y, A y f = 0) → (∃ g : V, g.val = 1 ∧ B g = 0) →
    Dense (D : Set C(X × Y,ℝ)) →
    (∀ f : U, ∀ g : V, tensor f.val g.val ∈ D) →
    (∀ (f : D) x y, ∃ u : U, ∃ v : V,
      (∀ z, u.val z = f.val (z,y)) ∧ (∀ w, v.val w = f.val (x,w)) ∧
      L f (x,y) = A y u x + B v y) →
    ∀ (e : I → U) (a : I → C(Y,ℝ)),
    (∀ i y, 0 ≤ a i y) →
    (∀ i y x, A y (e i) x = -(a i y) * (e i).val x) →
    (∀ W : Submodule ℝ C(X × Y,ℝ),
        (∀ i g, tensor (e i).val g ∈ W) → Dense (W : Set C(X × Y,ℝ))) →
    Generates L

theorem main : Claim := by
  sorry

end
end OMA.S_mo_476536
