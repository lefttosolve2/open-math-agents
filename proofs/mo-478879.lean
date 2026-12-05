import OMAStatements.S_mo_478879
import Mathlib

open scoped TensorProduct

open Polynomial

theorem OMA.aux_noZeroDiv (t y : ℚ[X] ⊗[ℚ] ℚ[X]) (h : t * y = 0) : t = 0 ∨ y = 0 := by
  have e := (polyEquivTensor ℚ ℚ[X]).symm
  have h2 : e t * e y = 0 := by rw [← map_mul, h, map_zero]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    exact (EmbeddingLike.map_eq_zero_iff).mp h3
  · right
    exact (EmbeddingLike.map_eq_zero_iff).mp h3

theorem OMA.aux_t_ne :
    ((X : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X]) - (1 : ℚ[X]) ⊗ₜ[ℚ] (X : ℚ[X]) : ℚ[X] ⊗[ℚ] ℚ[X]) ≠ 0 := by
  intro h
  have h2 := congrArg ((Algebra.TensorProduct.lmul' ℚ).comp
    (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ[X]) (Polynomial.aeval (0 : ℚ[X])))) h
  simp at h2

theorem OMA.solution : type_of% @OMA.S_mo_478879.main := by
  intro A
  letI inst : Algebra (A ⊗[ℚ] A) A :=
    (Algebra.TensorProduct.lmul' (S := A) ℚ).toRingHom.toAlgebra
  refine ⟨inferInstance, ?_⟩
  intro hproj
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hproj
  have halg : ∀ r : A ⊗[ℚ] A, algebraMap (A ⊗[ℚ] A) A r = Algebra.TensorProduct.lmul' ℚ r :=
    fun r => rfl
  set t : A ⊗[ℚ] A := (Polynomial.X : A) ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] (Polynomial.X : A) with ht
  have h1 : t • (1 : A) = 0 := by
    rw [Algebra.smul_def, halg, ht, map_sub, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    simp
  have h2 : t • s 1 = 0 := by
    rw [← map_smul, h1, map_zero]
  have h3 : s 1 = 0 := by
    ext p
    have h4 : t * (s 1) p = 0 := by
      have := DFunLike.congr_fun h2 p
      simpa [Finsupp.smul_apply, smul_eq_mul] using this
    rcases OMA.aux_noZeroDiv t _ h4 with h5 | h5
    · exact absurd h5 OMA.aux_t_ne
    · simpa using h5
  have h6 := LinearMap.congr_fun hs (1 : A)
  simp only [LinearMap.comp_apply, h3, map_zero, LinearMap.id_apply] at h6
  exact one_ne_zero h6.symm
