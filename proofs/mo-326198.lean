import OMAStatements.S_mo_326198

namespace OMA.S_mo_326198_Proof

open OMA.S_mo_326198
open MulOpposite

private lemma toEnveloping_ι (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (x : L) :
    toEnveloping R L (TensorAlgebra.ι R x) = UniversalEnvelopingAlgebra.ι R x := by
  simp [toEnveloping, UniversalEnvelopingAlgebra.mkAlgHom]

private lemma enveloping_ι_lie (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
        UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x := by
  simp [LieRing.of_associative_ring_bracket]

end OMA.S_mo_326198_Proof

/-- Proof of `OMA.S_mo_326198.main`: every Lie algebra `L` over a commutative ring `R` yields
a canonical Higgins Lie structure on `A = UniversalEnvelopingAlgebra R L` via `toEnveloping R L`
and `envelopingBracket R L x y = ι ⁅x, y⁆ = ι x * ι y - ι y * ι x`. -/
theorem OMA.solution : type_of% @OMA.S_mo_326198.main := by
  intro R L _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [OMA.S_mo_326198.envelopingBracket]
  · intro x y u v t
    have hL :
        MulOpposite.op (t * (TensorAlgebra.ι R u * TensorAlgebra.ι R v -
            TensorAlgebra.ι R v * TensorAlgebra.ι R u)) •
          OMA.S_mo_326198.envelopingBracket R L x y =
        OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) *
          (OMA.S_mo_326198.toEnveloping R L t *
            (OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R u) *
              OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R v) -
            OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R v) *
              OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R u))) := by
      show OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) *
          OMA.S_mo_326198.toEnveloping R L (t * (TensorAlgebra.ι R u * TensorAlgebra.ι R v -
            TensorAlgebra.ι R v * TensorAlgebra.ι R u)) = _
      simp only [map_mul, map_sub]
    have hR :
        ((TensorAlgebra.ι R x * TensorAlgebra.ι R y -
            TensorAlgebra.ι R y * TensorAlgebra.ι R x) * t) •
          OMA.S_mo_326198.envelopingBracket R L u v =
        ((OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R x) *
            OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R y) -
          OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R y) *
            OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R x)) *
          OMA.S_mo_326198.toEnveloping R L t) *
          OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅u, v⁆) := by
      show OMA.S_mo_326198.toEnveloping R L ((TensorAlgebra.ι R x * TensorAlgebra.ι R y -
          TensorAlgebra.ι R y * TensorAlgebra.ι R x) * t) *
          OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅u, v⁆) = _
      simp only [map_mul, map_sub]
    rw [hL, hR]
    simp only [OMA.S_mo_326198_Proof.toEnveloping_ι, OMA.S_mo_326198_Proof.enveloping_ι_lie,
      mul_assoc]
  · intro x y z
    change (OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) *
          OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R z) -
        OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R z) *
          OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆)) +
      (OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅y, z⁆) *
          OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R x) -
        OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R x) *
          OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅y, z⁆)) +
      (OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅z, x⁆) *
          OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R y) -
        OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R y) *
          OMA.S_mo_326198.toEnveloping R L (TensorAlgebra.ι R ⁅z, x⁆)) = 0
    simp only [OMA.S_mo_326198_Proof.toEnveloping_ι, OMA.S_mo_326198_Proof.enveloping_ι_lie]
    noncomm_ring
