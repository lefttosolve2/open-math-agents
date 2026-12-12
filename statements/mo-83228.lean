import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite shooting test for Hénon nondegeneracy
Source: https://mathoverflow.net/questions/83228
Use spherical harmonics for the stated positive radial solution.
This does not assume that a Jacobi field must be radial.

Write V=p r^α u^(p-1), B≥sup V, N≥2. For each degree l divide the
radial coefficient by r^l. Its regular solutions f form the linear
space S l, with equation (r^(d-1) f')' = -r^(d-1) V f, d=N+2l.
The regular initial value problem (equivalently its Volterra equation)
gives the shot z l with value one at zero. The only differential
estimate needed below comes from integrating once:
  d |f'(s)| ≤ B s max_[0,s]|f|.
Consequently for a≤x≤1 the increment is bounded by the stated
quantity with y a maximizer on [0,x]. We prove uniqueness at zero
from this estimate, rather than assuming simplicity.

For l=0 differentiation of the scaling family
τ^((2+α)/(p-1)) u(τr) gives a separate regular Jacobi field with
value u'(1)≠0 at the boundary by Hopf. Finally the kernel is nonzero
exactly when a regular mode has f(1)=0 and is nonzero on [0,1],
by spherical harmonic expansion and reconstruction. We reduce this
test to the finite list of positive l with N+2l≤B. It applies for
all the indicated powers and does not require the potential small.
-/

open Set
namespace OMA.S_mo_83228

theorem main : ∀ (N B : ℝ) (S : ℕ → Submodule ℝ (ℝ → ℝ)) (z : ℕ → ℝ → ℝ),
    2 ≤ N → 0 ≤ B →
    (∀ l f, f ∈ S l → ContinuousOn f (Icc 0 1)) →
    (∀ l f, f ∈ S l → ∀ a x, 0 ≤ a → a ≤ x → x ≤ 1 →
      ∃ y ∈ Icc 0 x, (N+2*l)*|f x - f a| ≤ B*(x-a)*|f y|) →
    (∀ l, z l ∈ S l ∧ z l 0 = 1) →
    (∃ w ∈ S 0, w 1 ≠ 0) →
    ((∃ l, ∃ f ∈ S l, f 1 = 0 ∧ ∃ x ∈ Icc 0 1, f x ≠ 0) ↔
      ∃ l : ℕ, 0 < l ∧ N+2*l ≤ B ∧ z l 1 = 0) := by
  sorry

end OMA.S_mo_83228
