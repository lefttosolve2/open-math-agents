import OMAStatements.S_mo_286429
import Mathlib

open scoped TensorProduct

theorem OMA.gen0 (x : ℤ) :
    ((x : ℤ) ⊗ₜ[ℤ] (1 : ℤᵐᵒᵖ) - (1 : ℤ) ⊗ₜ[ℤ] MulOpposite.op x : ℤ ⊗[ℤ] ℤᵐᵒᵖ) = 0 := by
  rw [sub_eq_zero]
  apply (TensorProduct.lid ℤ ℤᵐᵒᵖ).injective
  simp only [TensorProduct.lid_tmul]
  rw [zsmul_eq_mul, mul_one, one_smul, ← MulOpposite.op_intCast, Int.cast_id]

theorem OMA.nontriv : (1 : ℤ ⊗[ℤ] ℤᵐᵒᵖ) ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.lid ℤ ℤᵐᵒᵖ) h
  simp [Algebra.TensorProduct.one_def, TensorProduct.lid_tmul] at this

theorem OMA.solution : type_of% @OMA.S_mo_286429.main := by
  intro h
  have hR := h (RingCat.of ℤ)
  obtain ⟨T, p, ε, hε⟩ := hR (OMA.S_mo_286429.Enveloping (RingCat.of ℤ) ⧸
    OMA.S_mo_286429.balancing (RingHom.id (RingCat.of ℤ)))
  obtain ⟨h0, ⟨_, h0'⟩, _⟩ := hε (RingCat.of ℤ) (RingHom.id _) 0
  obtain ⟨h1, ⟨_, h1'⟩, _⟩ := hε (RingCat.of ℤ) (RingHom.id _) LinearMap.id
  have hz := (h1' 1).symm.trans (h0' 1)
  rw [LinearMap.id_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hz
  have hbot : OMA.S_mo_286429.balancing (RingHom.id (RingCat.of ℤ)) = ⊥ := by
    apply Submodule.span_eq_bot.2
    rintro _ ⟨x, rfl⟩
    exact OMA.gen0 x
  rw [hbot, Submodule.mem_bot] at hz
  exact OMA.nontriv hz
