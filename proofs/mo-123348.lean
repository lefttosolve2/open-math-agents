import OMAStatements.S_mo_123348
import Mathlib

-- Counterexample: R = ℂ[X], I = (X), 0 → I → R → R/I → 0. Tensoring with R/I sends the
-- nonzero element X ⊗ 1 of I ⊗ R/I to X ⊗ 1 = 1 ⊗ X•1 = 0 in R ⊗ R/I.

namespace OMA.P_mo_123348

open Polynomial TensorProduct

-- The ideal (X) of ℂ[X].
noncomputable abbrev J : Ideal ℂ[X] := Ideal.span {(X : ℂ[X])}

instance J_prime : (J).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

-- The generator X as an element of the ideal.
noncomputable def xJ : ↥J := ⟨X, Ideal.mem_span_singleton_self X⟩

-- The tensor X ⊗ 1.
noncomputable def t : ↥J ⊗[ℂ[X]] (ℂ[X] ⧸ J) := xJ ⊗ₜ[ℂ[X]] (1 : ℂ[X] ⧸ J)

theorem map_t : (LinearMap.rTensor (ℂ[X] ⧸ J) (Submodule.subtype J)) t = 0 := by
  have hX : (X : ℂ[X]) • (1 : ℂ[X] ⧸ J) = 0 := by
    have : (X : ℂ[X]) • (1 : ℂ[X] ⧸ J) = Ideal.Quotient.mk J X := by
      have h := Submodule.Quotient.mk_smul J (X : ℂ[X]) (1 : ℂ[X])
      rw [smul_eq_mul, mul_one] at h
      exact h.symm
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self X
  have h1 : (LinearMap.rTensor (ℂ[X] ⧸ J) (Submodule.subtype J)) t
      = (X : ℂ[X]) ⊗ₜ[ℂ[X]] (1 : ℂ[X] ⧸ J) := by
    simp [t, xJ]
  rw [h1]
  have h2 : (X : ℂ[X]) = (X : ℂ[X]) • (1 : ℂ[X]) := by
    rw [smul_eq_mul, mul_one]
  rw [h2, TensorProduct.smul_tmul, hX, TensorProduct.tmul_zero]

-- Division by X on the ideal (X).
noncomputable def e : ↥J ≃ₗ[ℂ[X]] ℂ[X] :=
  (LinearEquiv.toSpanNonzeroSingleton ℂ[X] ℂ[X] (X : ℂ[X]) X_ne_zero).symm

theorem e_xJ : e xJ = 1 := by
  unfold e xJ
  rw [LinearEquiv.symm_apply_eq]
  exact (LinearEquiv.toSpanNonzeroSingleton_one ℂ[X] ℂ[X] (X : ℂ[X]) X_ne_zero).symm

-- The linear map detecting t.
noncomputable def φ : ↥J ⊗[ℂ[X]] (ℂ[X] ⧸ J) →ₗ[ℂ[X]] (ℂ[X] ⧸ J) :=
  (TensorProduct.lid ℂ[X] (ℂ[X] ⧸ J)).toLinearMap.comp
    (LinearMap.rTensor (ℂ[X] ⧸ J) e.toLinearMap)

theorem φ_t : φ t = 1 := by
  simp [φ, t, e_xJ]

theorem t_ne_zero : t ≠ 0 := by
  intro h
  have h1 : φ t = 0 := by rw [h, map_zero]
  rw [φ_t] at h1
  have hne : (1 : ℂ[X] ⧸ J) ≠ 0 := by
    have : Nontrivial (ℂ[X] ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr J_prime.ne_top
    exact one_ne_zero
  exact hne h1

end OMA.P_mo_123348

open OMA.P_mo_123348 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := by
  intro hmain
  have h := hmain ℂ ℂ[X] J ↥J ℂ[X] (ℂ[X] ⧸ J) (Submodule.subtype J) (Submodule.mkQ J)
    (Submodule.injective_subtype J) (LinearMap.exact_subtype_mkQ J) (Submodule.mkQ_surjective J)
  have h0 : t = 0 := h (by rw [map_t, map_zero])
  exact t_ne_zero h0
