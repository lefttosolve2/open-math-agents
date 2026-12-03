import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  obtain ⟨m1, hm1⟩ : ∃ m : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ,
      m = Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ,
      m = Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) :=
    ⟨_, rfl⟩
  have hp1 : (RingHom.ker m1.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hp2 : (RingHom.ker m2.toRingHom).IsPrime := RingHom.ker_isPrime _
  have heq := @hinj ⟨RingHom.ker m1.toRingHom, hp1⟩ ⟨RingHom.ker m2.toRingHom, hp2⟩
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have hker : RingHom.ker m1.toRingHom = RingHom.ker m2.toRingHom :=
    congrArg PrimeSpectrum.asIdeal heq
  have hu : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I : ℂ ⊗[ℝ] ℂ)
      ∈ RingHom.ker m1.toRingHom := by
    rw [RingHom.mem_ker]
    show m1 (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) = 0
    rw [hm1, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul]
    simp
  rw [hker, RingHom.mem_ker] at hu
  have hu' : m2 (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) = 0 := hu
  rw [hm2, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul] at hu'
  simp at hu'
