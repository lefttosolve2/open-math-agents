import OMAStatements.S_mo_448993
open OMA.S_mo_448993
namespace OMAAux_S_mo_448993

theorem main_aux : ∃ f : K →ₗ[K] K →ₗ[K] K,
    (∀ x y, f x y - f y x = 0) ∧ IsEmpty (Module Aᵐᵒᵖ K)  := by
  refine ⟨0, fun x y => by simp, ⟨fun m => ?_⟩⟩
  have nil : ∀ a : A, a * a = 0 → ∀ x : K, MulOpposite.op a • x = 0 := by
    intro a ha x
    have two : ∀ y : K, y ≠ 0 → y = 1 := by decide
    by_contra h
    have hx : x ≠ 0 := fun e => h (by rw [e, smul_zero])
    have h1 : MulOpposite.op a • x = x := by rw [two _ h, two _ hx]
    have h2 : MulOpposite.op a • (MulOpposite.op a • x) = 0 := by
      rw [smul_smul, ← MulOpposite.op_mul, ha, MulOpposite.op_zero, zero_smul]
    rw [h1, h1] at h2
    exact hx h2
  have n1 : (!![0,1;0,0] : A) * !![0,1;0,0] = 0 := by decide
  have n2 : (!![0,0;1,0] : A) * !![0,0;1,0] = 0 := by decide
  have hsum : (!![0,1;0,0] : A) * !![0,0;1,0] + !![0,0;1,0] * !![0,1;0,0] = 1 := by decide
  have key : (1:K) = 0 := by
    calc (1:K) = MulOpposite.op (1:A) • (1:K) := by rw [MulOpposite.op_one, one_smul]
      _ = 0 := by
        rw [← hsum, MulOpposite.op_add, add_smul, MulOpposite.op_mul, MulOpposite.op_mul, mul_smul,
          mul_smul]
        rw [nil _ n1 (1:K), nil _ n2 (1:K), smul_zero, smul_zero, add_zero]
  exact one_ne_zero key
end OMAAux_S_mo_448993

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by exact @OMAAux_S_mo_448993.main_aux
