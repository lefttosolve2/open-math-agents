import OMAStatements.S_mo_291001
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_291001.main := by
  intro K L _ _ _ _ hdim hdom
  let m := Algebra.TensorProduct.productMap (AlgHom.id K L) (AlgHom.id K L)
  have hfield : IsField (L ⊗[K] L) := isField_of_isIntegral_of_isField' (R := K) (hR := Field.toIsField K)
  have hinj : Function.Injective m := by
    apply (injective_iff_map_eq_zero m).mpr
    intro x hx
    by_contra he
    obtain ⟨y,hy⟩ := hfield.mul_inv_cancel he
    have h := congrArg m hy
    simp [hx] at h
  have hle := LinearMap.finrank_le_finrank_of_injective (f := m.toLinearMap) hinj
  rw [Module.finrank_tensorProduct] at hle
  nlinarith
