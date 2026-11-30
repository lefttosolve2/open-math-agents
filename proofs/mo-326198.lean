import OMAStatements.S_mo_326198

open MulOpposite OMA.S_mo_326198

namespace MO326198Proof

lemma toEnveloping_bracket {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) =
      toEnveloping R L (TensorAlgebra.ι R x) * toEnveloping R L (TensorAlgebra.ι R y) -
      toEnveloping R L (TensorAlgebra.ι R y) * toEnveloping R L (TensorAlgebra.ι R x) := by
  have h : toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆ + TensorAlgebra.ι R y * TensorAlgebra.ι R x) =
      toEnveloping R L (TensorAlgebra.ι R x * TensorAlgebra.ι R y) :=
    Quotient.sound <| RingCon.le_ringConGen _ _ (UniversalEnvelopingAlgebra.Rel.lie_compat x y)
  simp only [map_add, map_mul] at h
  exact eq_sub_of_add_eq h

lemma main_proof : type_of% @OMA.S_mo_326198.main := by
  intro R L _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change toEnveloping R L (TensorAlgebra.ι R ⁅x, x⁆) = 0
    rw [lie_self, map_zero, map_zero]
  · intro x y u v t
    change toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) *
        toEnveloping R L (t * (TensorAlgebra.ι R u * TensorAlgebra.ι R v -
          TensorAlgebra.ι R v * TensorAlgebra.ι R u)) =
      toEnveloping R L ((TensorAlgebra.ι R x * TensorAlgebra.ι R y -
          TensorAlgebra.ι R y * TensorAlgebra.ι R x) * t) *
        toEnveloping R L (TensorAlgebra.ι R ⁅u, v⁆)
    simp only [map_mul, map_sub]
    rw [toEnveloping_bracket x y, toEnveloping_bracket u v, mul_assoc]
  · intro x y z
    change (toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) * toEnveloping R L (TensorAlgebra.ι R z) -
        toEnveloping R L (TensorAlgebra.ι R z) * toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆)) +
      (toEnveloping R L (TensorAlgebra.ι R ⁅y, z⁆) * toEnveloping R L (TensorAlgebra.ι R x) -
        toEnveloping R L (TensorAlgebra.ι R x) * toEnveloping R L (TensorAlgebra.ι R ⁅y, z⁆)) +
      (toEnveloping R L (TensorAlgebra.ι R ⁅z, x⁆) * toEnveloping R L (TensorAlgebra.ι R y) -
        toEnveloping R L (TensorAlgebra.ι R y) * toEnveloping R L (TensorAlgebra.ι R ⁅z, x⁆)) = 0
    rw [← toEnveloping_bracket ⁅x, y⁆ z, ← toEnveloping_bracket ⁅y, z⁆ x,
      ← toEnveloping_bracket ⁅z, x⁆ y]
    rw [← map_add, ← map_add, ← map_add, ← map_add]
    have hj : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have h := lie_jacobi x y z
      have h1 : ⁅x, ⁅y, z⁆⁆ = -⁅⁅y, z⁆, x⁆ := (lie_skew x ⁅y, z⁆).symm
      have h2 : ⁅y, ⁅z, x⁆⁆ = -⁅⁅z, x⁆, y⁆ := (lie_skew y ⁅z, x⁆).symm
      have h3 : ⁅z, ⁅x, y⁆⁆ = -⁅⁅x, y⁆, z⁆ := (lie_skew z ⁅x, y⁆).symm
      rw [h1, h2, h3] at h
      rw [← neg_eq_zero]
      calc -(⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆)
          = -⁅⁅y, z⁆, x⁆ + -⁅⁅z, x⁆, y⁆ + -⁅⁅x, y⁆, z⁆ := by abel
        _ = 0 := h
    rw [hj, map_zero, map_zero]

end MO326198Proof

theorem OMA.solution : type_of% @OMA.S_mo_326198.main :=
  MO326198Proof.main_proof
