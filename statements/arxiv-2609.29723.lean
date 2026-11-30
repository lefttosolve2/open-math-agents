import Mathlib

/-!
# Strong and weak Jacobi indices differ by at most one

Márcio Batista and Matheus B. Martins, *Morse index, topology, and ends of
minimal surfaces with noncompact free boundary*, equation (2.3).
https://arxiv.org/abs/2609.29723

The indices are suprema of the dimensions of finite-dimensional negative
subspaces for the Jacobi form. For the weak index the subspaces must lie
in the kernel of the integral functional. Here the smooth compactly
supported test space and its integral are represented by a real vector
space and a real-valued linear functional, since (2.3) is linear algebra.
-/

namespace OMA.S_arxiv_2609_29723

open scoped ENat

noncomputable def jacobiIndex {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : LinearMap.BilinForm ℝ V) (D : Submodule ℝ V) : ℕ∞ :=
  ⨆ W : {W : Submodule ℝ V // Module.Finite ℝ W ∧ W ≤ D ∧
      ∀ x ∈ W, x ≠ 0 → Q x x < 0}, (Module.finrank ℝ W.val : ℕ∞)

theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V]
    (Q : LinearMap.BilinForm ℝ V) (integral : V →ₗ[ℝ] ℝ),
    jacobiIndex Q integral.ker ≤ jacobiIndex Q ⊤ ∧
    jacobiIndex Q ⊤ ≤ jacobiIndex Q integral.ker + 1 := by
  sorry

end OMA.S_arxiv_2609_29723
