import OMAStatements.S_mo_291001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291001.main := by
  intro K L _ _ _ hfin hn hdom
  let μ : TensorProduct K L L →ₐ[K] L := Algebra.TensorProduct.lmul' K
  have hinj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hi : Function.Injective (LinearMap.mulLeft K x) := fun a b h => mul_left_cancel₀ hx0 h
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
    have h1 := congrArg μ hy
    rw [LinearMap.mulLeft_apply, map_mul, hx, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have := LinearMap.finrank_le_finrank_of_injective (f := μ.toLinearMap) hinj
  rw [Module.finrank_tensorProduct] at this
  nlinarith
