import OMAStatements.S_mo_230947
import Mathlib

/-- A ring hom from the Laurent polynomial ring to the integers is determined by its value at `t`. -/
lemma OMA.aux_ext (ψ₁ ψ₂ : AddMonoidAlgebra ℤ ℤ →+* ℤ)
    (h : ψ₁ (AddMonoidAlgebra.single 1 1) = ψ₂ (AddMonoidAlgebra.single 1 1)) : ψ₁ = ψ₂ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    have hr : (AddMonoidAlgebra.single (0 : ℤ) r : AddMonoidAlgebra ℤ ℤ)
        = ((r : ℤ) : AddMonoidAlgebra ℤ ℤ) := by
      rw [AddMonoidAlgebra.intCast_def]
      simp
    rw [hr, map_intCast, map_intCast]
  · have key : ((ψ₁ : AddMonoidAlgebra ℤ ℤ →* ℤ).comp (AddMonoidAlgebra.of ℤ ℤ))
        = ((ψ₂ : AddMonoidAlgebra ℤ ℤ →* ℤ).comp (AddMonoidAlgebra.of ℤ ℤ)) := by
      apply MonoidHom.ext_mint
      simpa [AddMonoidAlgebra.of_apply] using h
    intro m
    have hm := DFunLike.congr_fun key (Multiplicative.ofAdd m)
    simpa [AddMonoidAlgebra.of_apply] using hm

/-- The value at `t` of a ring hom from the Laurent polynomial ring to the integers is a unit. -/
lemma OMA.aux_unit (ψ : AddMonoidAlgebra ℤ ℤ →+* ℤ) :
    ψ (AddMonoidAlgebra.single 1 1) = 1 ∨ ψ (AddMonoidAlgebra.single 1 1) = -1 := by
  have h : ψ (AddMonoidAlgebra.single 1 1) * ψ (AddMonoidAlgebra.single (-1) 1) = 1 := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single]
    simp [← AddMonoidAlgebra.one_def]
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h)

/-- Evaluation of the tensor algebra at the integer `n`. -/
noncomputable def OMA.phi (n : ℤ) : TensorAlgebra ℤ ℤ →+* ℤ :=
  (TensorAlgebra.lift ℤ (n • LinearMap.id : ℤ →ₗ[ℤ] ℤ)).toRingHom

lemma OMA.phi_ι (n : ℤ) : OMA.phi n (TensorAlgebra.ι ℤ 1) = n := by
  simp [OMA.phi]

theorem OMA.solution : type_of% @OMA.S_mo_230947.main := by
  rintro ⟨e⟩
  have inj : ∀ m n : ℤ, (OMA.phi m).comp e.symm.toRingHom = (OMA.phi n).comp e.symm.toRingHom →
      m = n := by
    intro m n h
    have h' := congrArg (fun f : AddMonoidAlgebra ℤ ℤ →+* ℤ => f (e (TensorAlgebra.ι ℤ 1))) h
    simpa [OMA.phi_ι] using h'
  have h0 := OMA.aux_unit ((OMA.phi 0).comp e.symm.toRingHom)
  have h1 := OMA.aux_unit ((OMA.phi 1).comp e.symm.toRingHom)
  have h2 := OMA.aux_unit ((OMA.phi 2).comp e.symm.toRingHom)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  all_goals first
    | exact absurd (inj 0 1 (OMA.aux_ext _ _ (h0.trans h1.symm))) (by norm_num)
    | exact absurd (inj 0 2 (OMA.aux_ext _ _ (h0.trans h2.symm))) (by norm_num)
    | exact absurd (inj 1 2 (OMA.aux_ext _ _ (h1.trans h2.symm))) (by norm_num)
