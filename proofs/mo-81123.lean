import OMAStatements.S_mo_81123
import Mathlib

-- Problem: mo-81123, the group algebra C[G] is a product of matrix algebras, and the determinant of left
-- multiplication by a vanishes exactly when some matrix block of a is singular
-- Upstream: formal-conjectures statements/mo-81123.lean:0 (declaration OMA.S_mo_81123.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: Maschke and Wedderburn-Artin from Mathlib; both determinant conditions say that a is not a unit.

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  haveI : NeZero ((Nat.card G : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, fun a => ?_⟩
  have hunit : (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det ≠ 0 ↔ ∀ i, (e a i).det ≠ 0 := by
    constructor
    · intro h
      have hu : IsUnit (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) :=
        (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
      obtain ⟨u, hu'⟩ := hu
      have h1 : ((u : Module.End ℂ (MonoidAlgebra ℂ G)) *
          (↑u⁻¹ : Module.End ℂ (MonoidAlgebra ℂ G))) 1 = 1 := by
        rw [Units.mul_inv]
        rfl
      rw [hu'] at h1
      have hab : a * ((↑u⁻¹ : Module.End ℂ (MonoidAlgebra ℂ G)) 1) = 1 := h1
      intro i
      have h2 := congrArg (fun f => f i) (congrArg e hab)
      simp only [map_mul, map_one, Pi.mul_apply, Pi.one_apply] at h2
      have h3 := congrArg Matrix.det h2
      rw [Matrix.det_mul, Matrix.det_one] at h3
      exact left_ne_zero_of_mul_eq_one h3
    · intro h
      have hinv : e a * (fun i => (e a i)⁻¹) = 1 := by
        funext i
        simp only [Pi.mul_apply, Pi.one_apply]
        exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h i))
      have hab : a * e.symm (fun i => (e a i)⁻¹) = 1 := by
        apply e.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, hinv, map_one]
      have h4 : (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) *
          (Algebra.lmul ℂ (MonoidAlgebra ℂ G) (e.symm fun i => (e a i)⁻¹)) = 1 := by
        rw [← map_mul, hab, map_one]
      have h5 := congrArg LinearMap.det h4
      rw [map_mul, map_one] at h5
      exact left_ne_zero_of_mul_eq_one h5
  rw [← not_iff_not]
  push_neg
  exact hunit
