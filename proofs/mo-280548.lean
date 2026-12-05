import OMAStatements.S_mo_280548
import Mathlib

/-!
The statement is false: such a T is a separability idempotent, and the dual numbers Q[e]
are not separable. The linear form psi (x (x) y) = snd (unop x) * fst y satisfies
psi (S * (op e (x) 1)) = fst (mult S) and psi ((1 (x) e) * S) = 0, so the first two
identities give 1 = fst (mult T) = 0.
-/

open TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280548.main) := by
  intro h
  obtain ⟨T, h1, h2, -⟩ := h ℚ (DualNumber ℚ)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (DualNumber ℚ)ᵐᵒᵖ ⊗[ℚ] DualNumber ℚ →ₗ[ℚ] ℚ, ∀ x y,
      ψ (x ⊗ₜ[ℚ] y) = TrivSqZeroExt.snd x.unop * TrivSqZeroExt.fst y := by
    refine ⟨TensorProduct.lift (LinearMap.mk₂ ℚ (fun (x : (DualNumber ℚ)ᵐᵒᵖ) (y : DualNumber ℚ) =>
      TrivSqZeroExt.snd x.unop * TrivSqZeroExt.fst y) ?_ ?_ ?_ ?_), fun _ _ => rfl⟩
    · intro a b c
      simp only [MulOpposite.unop_add, TrivSqZeroExt.snd_add]
      ring
    · intro r a b
      simp only [MulOpposite.unop_smul, TrivSqZeroExt.snd_smul, smul_eq_mul]
      ring
    · intro a b c
      simp only [TrivSqZeroExt.fst_add]
      ring
    · intro r a b
      simp only [TrivSqZeroExt.fst_smul, smul_eq_mul]
      ring
  have hm : ∀ (x : (DualNumber ℚ)ᵐᵒᵖ) (y : DualNumber ℚ),
      OMA.S_mo_280548.mult ℚ (DualNumber ℚ) (x ⊗ₜ[ℚ] y) = x.unop * y := fun _ _ => rfl
  have hA : ∀ S : (DualNumber ℚ)ᵐᵒᵖ ⊗[ℚ] DualNumber ℚ,
      ψ (S * (MulOpposite.op (DualNumber.eps : DualNumber ℚ) ⊗ₜ[ℚ] (1 : DualNumber ℚ)))
        = TrivSqZeroExt.fst (OMA.S_mo_280548.mult ℚ (DualNumber ℚ) S) := by
    intro S
    induction S using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, map_zero, TrivSqZeroExt.fst_zero]
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hψ, hm, MulOpposite.unop_mul,
        MulOpposite.unop_op, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
        TrivSqZeroExt.fst_mul]
      ring
    | add x y ihx ihy => rw [add_mul, map_add, map_add, TrivSqZeroExt.fst_add, ihx, ihy]
  have hB : ∀ S : (DualNumber ℚ)ᵐᵒᵖ ⊗[ℚ] DualNumber ℚ,
      ψ (((1 : (DualNumber ℚ)ᵐᵒᵖ) ⊗ₜ[ℚ] (DualNumber.eps : DualNumber ℚ)) * S) = 0 := by
    intro S
    induction S using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero]
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hψ, TrivSqZeroExt.fst_mul, DualNumber.fst_eps,
        zero_mul, mul_zero]
    | add x y ihx ihy => rw [mul_add, map_add, ihx, ihy, add_zero]
  have e1 := hA T
  rw [h1 DualNumber.eps, hB T, h2, TrivSqZeroExt.fst_one] at e1
  exact zero_ne_one e1
