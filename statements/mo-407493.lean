import Mathlib

/-!
# Which 4D point groups force an isotropic moment of inertia?

Source: https://mathoverflow.net/questions/407493
Credit: @pankajarm

What is stated:
We characterize exactly which finite 4D point groups (finite subgroups `G` of the orthogonal group
`O(4)`) force every `G`-invariant mass distribution in `ℝ⁴` to have an isotropic moment of inertia
tensor. Specifically, a finite subgroup `G ≤ O(4)` forces every `G`-invariant finitely supported
nonnegative point-mass system in `ℝ⁴` to have a scalar inertia tensor if and only if the defining
representation of `G` on `ℝ⁴` is irreducible over `ℝ`, which in turn holds if and only if `G` is
not conjugate in `O(4)` to a subgroup of `O(1) × O(3)` or `O(2) × O(2)`.

Reading choices:
- A 4D point group is modeled as a finite subgroup `G` of `Matrix.orthogonalGroup (Fin 4) ℝ`.
- A 4D object (mass distribution) is modeled as a finitely supported nonnegative mass function
  `m : (Fin 4 → ℝ) →₀ ℝ` (`∀ x, 0 ≤ m x`), invariant under `G` (`∀ g ∈ G, ∀ x, m (g.1.mulVec x) = m x`).
- The moment of inertia tensor `inertiaTensor m` is defined as
  `∑ x, m x • ((∑ k, (x k)^2) • 1 - x xᵀ)`. In 4D, rotational inertia in a 2-plane spanned by
  orthonormal vectors `u, v` is `uᵀ M u + vᵀ M v` where `M = ∑ x, m x • x xᵀ`
  is the second-moment matrix, and the inertia operator on bivectors `ω ↦ ω M + M ω` is scalar if
  and only if `M` is scalar, which is equivalent to `inertiaTensor m = (tr M) • 1 - M` being scalar.
- The subgroups `BlockO1O3` and `BlockO2O2` represent the standard block-diagonal embeddings of
  `O(1) × O(3)` and `O(2) × O(2)` inside `O(4)`.

Asks left out:
- Enumerating the Conway-Smith / Coxeter names of the irreducible finite subgroups of `O(4)`
  (which include infinite families of imprimitive groups) is not separately stated; the exact
  characterization in terms of real irreducibility and non-conjugacy into `O(1) × O(3)` or
  `O(2) × O(2)` settles the classification question cleanly.

How the source settles it:
The answer observes that a `G`-invariant non-isotropic inertia ellipsoid yields a nontrivial
orthogonal decomposition of `ℝ⁴` into `G`-invariant eigenspaces, so `G` forces an isotropic moment
of inertia precisely when its defining representation on `ℝ⁴` is irreducible over `ℝ`, i.e., when
`G` is not conjugate in `O(4)` to a subgroup of `O(1) × O(3)` or `O(2) × O(2)`.
-/

namespace OMA.S_mo_407493

/-- The 4D moment of inertia tensor of a finitely supported mass distribution `m` on `ℝ⁴`,
given by `I = ∑ x, m(x) (‖x‖² · 1 - x xᵀ)`. -/
noncomputable def inertiaTensor (m : (Fin 4 → ℝ) →₀ ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  m.sum fun x w =>
    w • ((∑ k : Fin 4, (x k) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      Matrix.of fun i j => x i * x j)

/-- A subgroup `G ≤ O(4)` forces an isotropic moment of inertia if every `G`-invariant
finitely supported nonnegative mass distribution has a scalar inertia tensor. -/
def ForcesIsotropicInertia (G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ)) : Prop :=
  ∀ (m : (Fin 4 → ℝ) →₀ ℝ),
    (∀ x, 0 ≤ m x) →
    (∀ g ∈ G, ∀ x, m (g.1.mulVec x) = m x) →
    ∃ c : ℝ, inertiaTensor m = c • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- The defining representation of `G ≤ O(4)` on `ℝ⁴` is irreducible over `ℝ` if the only
`G`-invariant linear subspaces are `⊥` and `⊤`. -/
def IsIrreducibleAction (G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ)) : Prop :=
  ∀ W : Submodule ℝ (Fin 4 → ℝ),
    (∀ g ∈ G, ∀ v ∈ W, g.1.mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- The standard block-diagonal subgroup `O(1) × O(3) ≤ O(4)`. -/
def BlockO1O3 : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ) where
  carrier := {A | ∀ i j : Fin 4, (i = 0 ↔ j ≠ 0) → A.1 i j = 0}
  one_mem' := by
    intro i j hij
    have hne : i ≠ j := by
      intro h
      subst h
      by_cases hi : i = 0
      · exact hij.mp hi hi
      · exact hi (hij.mpr hi)
    simp [Matrix.one_apply_ne hne]
  mul_mem' := by
    intro A B hA hB i j hij
    change (A.1 * B.1) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = 0
    · by_cases hi : i = 0
      · have hj : j ≠ 0 := hij.mp hi
        rw [hk, hB 0 j (by simp [hj]), mul_zero]
      · rw [hk, hA i 0 (by simp [hi]), zero_mul]
    · by_cases hi : i = 0
      · rw [hA i k (by simp [hi, hk]), zero_mul]
      · have hj : j = 0 := by
          by_contra h
          exact hi (hij.mpr h)
        rw [hj, hB k 0 (by simp [hk]), mul_zero]
  inv_mem' := by
    intro A hA i j hij
    change (Matrix.transpose A.1) i j = 0
    rw [Matrix.transpose_apply]
    exact hA j i (by tauto)

/-- The standard block-diagonal subgroup `O(2) × O(2) ≤ O(4)`. -/
def BlockO2O2 : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ) where
  carrier := {A | ∀ i j : Fin 4, (i.val < 2 ↔ 2 ≤ j.val) → A.1 i j = 0}
  one_mem' := by
    intro i j hij
    have hne : i ≠ j := by
      intro h
      subst h
      omega
    simp [Matrix.one_apply_ne hne]
  mul_mem' := by
    intro A B hA hB i j hij
    change (A.1 * B.1) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < 2
    · by_cases hi : i.val < 2
      · have hj : 2 ≤ j.val := hij.mp hi
        rw [hB k j (by omega), mul_zero]
      · rw [hA i k (by omega), zero_mul]
    · by_cases hi : i.val < 2
      · rw [hA i k (by omega), zero_mul]
      · have hj : j.val < 2 := by omega
        rw [hB k j (by omega), mul_zero]
  inv_mem' := by
    intro A hA i j hij
    change (Matrix.transpose A.1) i j = 0
    rw [Matrix.transpose_apply]
    exact hA j i (by omega)

theorem main :
    ∀ (G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ)), Finite G →
      (ForcesIsotropicInertia G ↔ IsIrreducibleAction G) ∧
      (IsIrreducibleAction G ↔
        ¬ ∃ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
            (∀ g ∈ G, Q * g * Q⁻¹ ∈ BlockO1O3) ∨
            (∀ g ∈ G, Q * g * Q⁻¹ ∈ BlockO2O2)) := by
  sorry

end OMA.S_mo_407493
