import OMAStatements.S_mo_326198

open OMA.S_mo_326198

namespace OMA.P_mo_326198
variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

theorem lsmul (t : TensorAlgebra R L) (a : UniversalEnvelopingAlgebra R L) :
    t • a = toEnveloping R L t * a := rfl

theorem rsmul (t : TensorAlgebra R L) (a : UniversalEnvelopingAlgebra R L) :
    MulOpposite.op t • a = a * toEnveloping R L t := rfl

theorem br (x y : L) : envelopingBracket R L x y =
    toEnveloping R L (TensorAlgebra.ι R x) * toEnveloping R L (TensorAlgebra.ι R y)
      - toEnveloping R L (TensorAlgebra.ι R y) * toEnveloping R L (TensorAlgebra.ι R x) := by
  letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
  show toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) = _
  exact ((UniversalEnvelopingAlgebra.ι R (L := L)).map_lie x y).trans
    (LieRing.of_associative_ring_bracket _ _)
end OMA.P_mo_326198

theorem OMA.solution : type_of% @OMA.S_mo_326198.main := by
  intro R L _ _ _
  refine ⟨fun x => ?_, fun x y u v t => ?_, fun x y z => ?_⟩
  · rw [OMA.P_mo_326198.br, sub_self]
  · rw [OMA.P_mo_326198.rsmul, OMA.P_mo_326198.lsmul, OMA.P_mo_326198.br, OMA.P_mo_326198.br]
    simp only [map_mul, map_sub]
    noncomm_ring
  · simp only [OMA.P_mo_326198.rsmul, OMA.P_mo_326198.lsmul, OMA.P_mo_326198.br]
    noncomm_ring
