import OMAStatements.S_mo_295630
import Mathlib

/-!
# Proof for MathOverflow 295630

Proves all three conjuncts of `OMA.S_mo_295630.main`:
1. The first projection of `(z, (z : ZMod 2))` is `z`.
2. `ℤ × ZMod 2` is not flat over `ℤ`: tensoring multiplication by `2 : ℤ →ₗ[ℤ] ℤ` kills the
   nonzero element `(0, 1) ⊗ₜ 1`.
3. In any commutative ring `R`, elements satisfying `2 * x = 0` and `x ^ 2 = x` are closed under
   addition and negation.
-/

namespace OMA.P_mo_295630

end OMA.P_mo_295630

open scoped TensorProduct

/-- Proves `OMA.S_mo_295630.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_295630.main := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro hflat
    let M := ℤ × ZMod 2
    let f : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
    have hf_inj : Function.Injective f := by
      intro a b hab
      change (2 : ℤ) * a = 2 * b at hab
      omega
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := M) f hf_inj
    let z : M ⊗[ℤ] ℤ := ((0, (1 : ZMod 2)) : M) ⊗ₜ[ℤ] (1 : ℤ)
    have hz_ne0 : z ≠ 0 := by
      intro hz0
      have hrid := congr_arg (TensorProduct.rid ℤ M) hz0
      rw [TensorProduct.rid_tmul, one_smul, map_zero] at hrid
      exact (by decide : ((0, (1 : ZMod 2)) : M) ≠ 0) hrid
    have hfz : f.lTensor M z = 0 := by
      change ((0, (1 : ZMod 2)) : M) ⊗ₜ[ℤ] ((2 : ℤ) * 1) = 0
      have h21 : (2 : ℤ) * 1 = (2 : ℤ) • (1 : ℤ) := rfl
      rw [h21, ← TensorProduct.smul_tmul]
      have h20 : (2 : ℤ) • ((0, (1 : ZMod 2)) : M) = 0 := by decide
      rw [h20, TensorProduct.zero_tmul]
    exact hz_ne0 (hinj (hfz.trans (map_zero _).symm))
  · intro R _ x y hx2 hxsq hy2 hysq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_add, hx2, hy2, add_zero]
    · calc (x + y) ^ 2 = x ^ 2 + (2 * x) * y + y ^ 2 := by ring
        _ = x + y := by rw [hxsq, hx2, zero_mul, add_zero, hysq]
    · rw [mul_neg, hx2, neg_zero]
    · calc (-x) ^ 2 = x ^ 2 := by ring
        _ = x - 2 * x := by rw [hxsq, hx2, sub_zero]
        _ = -x := by ring
