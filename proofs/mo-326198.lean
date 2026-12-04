import OMAStatements.S_mo_326198
import Mathlib

namespace OMA.P_mo_326198

open OMA.S_mo_326198

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The defining relation of the universal enveloping algebra, in commutator form. -/
theorem key (x y : L) :
    toEnveloping R L (TensorAlgebra.ι R x) * toEnveloping R L (TensorAlgebra.ι R y)
        - toEnveloping R L (TensorAlgebra.ι R y) * toEnveloping R L (TensorAlgebra.ι R x)
      = toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) := by
  letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
  have h := (UniversalEnvelopingAlgebra.ι R (L := L)).map_lie x y
  rw [LieRing.of_associative_ring_bracket] at h
  simp only [UniversalEnvelopingAlgebra.ι_apply] at h
  exact h.symm

theorem key' (x y : L) :
    toEnveloping R L (TensorAlgebra.ι R x * TensorAlgebra.ι R y
        - TensorAlgebra.ι R y * TensorAlgebra.ι R x)
      = toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) := by
  rw [map_sub, map_mul, map_mul, key]

theorem smul_def (t : TensorAlgebra R L) (a : UniversalEnvelopingAlgebra R L) :
    t • a = toEnveloping R L t * a := rfl

theorem op_smul_def (t : TensorAlgebra R L) (a : UniversalEnvelopingAlgebra R L) :
    MulOpposite.op t • a = a * toEnveloping R L t := rfl

theorem bracket_def (x y : L) :
    envelopingBracket R L x y = toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) := rfl

theorem jacobi_left (x y z : L) : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← neg_add, ← neg_add,
    lie_jacobi, neg_zero]

end OMA.P_mo_326198

open OMA.S_mo_326198 OMA.P_mo_326198 in
theorem OMA.solution : type_of% @OMA.S_mo_326198.main := by
  intro R L _ _ _
  refine { bracket_self := ?_, bracket_mul_comm := ?_, jacobi := ?_ }
  · intro x
    rw [bracket_def, lie_self, map_zero, map_zero]
  · intro x y u v t
    rw [op_smul_def, smul_def, bracket_def, bracket_def, map_mul, map_mul, key', key', mul_assoc]
  · intro x y z
    rw [op_smul_def, op_smul_def, op_smul_def, smul_def, smul_def, smul_def, bracket_def,
      bracket_def, bracket_def, key, key, key, ← map_add, ← map_add, ← map_add, ← map_add,
      jacobi_left, map_zero, map_zero]
