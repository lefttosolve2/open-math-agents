import OMAStatements.S_mo_301548
import Mathlib.Algebra.QuaternionBasis

namespace OMA.mo301548

open QuaternionAlgebra
open scoped Quaternion

def fwdBasis {K : Type*} [Field K] (a b u v : K) :
    QuaternionAlgebra.Basis ℍ[K,a,1,b] a 1 (b * (u ^ 2 + u * v - a * v ^ 2)) where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, u, v⟩
  k := ⟨0, 0, a * v, u + v⟩
  i_mul_i := by ext <;> simp
  j_mul_j := by ext <;> simp <;> ring
  i_mul_j := by ext <;> simp
  j_mul_i := by ext <;> simp

def bwdBasis {K : Type*} [Field K] (a b u v w : K) (hw : (u ^ 2 + u * v - a * v ^ 2) * w = 1) :
    QuaternionAlgebra.Basis ℍ[K,a,1,b * (u ^ 2 + u * v - a * v ^ 2)] a 1 b where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, w * (u + v), -(w * v)⟩
  k := ⟨0, 0, -(w * (a * v)), w * u⟩
  i_mul_i := by ext <;> simp
  j_mul_j := by
    ext <;> simp <;> first | ring1 | linear_combination b * ((u ^ 2 + u * v - a * v ^ 2) * w + 1) * hw
  i_mul_j := by ext <;> simp <;> ring
  j_mul_i := by ext <;> simp <;> ring

end OMA.mo301548

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := by
  intro K _ _ a b u v hb N hN
  have hN' : u ^ 2 + u * v - a * v ^ 2 ≠ 0 := hN
  have hw := mul_inv_cancel₀ hN'
  refine ⟨AlgEquiv.ofAlgHom (OMA.mo301548.fwdBasis a b u v).liftHom
    (OMA.mo301548.bwdBasis a b u v _ hw).liftHom ?_ ?_⟩
  · ext <;> simp [QuaternionAlgebra.Basis.lift,
      OMA.mo301548.fwdBasis, OMA.mo301548.bwdBasis] <;> first | ring1 | linear_combination hw
  · ext <;> simp [QuaternionAlgebra.Basis.lift,
      OMA.mo301548.fwdBasis, OMA.mo301548.bwdBasis] <;> first | ring1 | linear_combination hw
