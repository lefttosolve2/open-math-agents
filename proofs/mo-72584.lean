import OMAStatements.S_mo_72584
import Mathlib

/-!
Pure algebra of derivations. The second and third identities hold by unfolding the commutator of
derivations and the tensor Lie derivative. For the first one, the Jacobi identity of `P + Q` minus those
of `P` and `Q`, evaluated at `h`, is the mixed Jacobi identity, which is exactly the claimed relation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_72584.main := by
  intro E _ _ _ G _ _ _ _ _ _ P Q hP hQ hPQ f g h
  refine ⟨?_, ?_, ?_⟩
  · have hm := DFunLike.congr_fun (hPQ.2 f g) h
    have hp := DFunLike.congr_fun (hP.2 f g) h
    have hq := DFunLike.congr_fun (hQ.2 f g) h
    simp only [LinearMap.add_apply, Derivation.add_apply, map_add,
      Derivation.commutator_apply] at hm hp hq
    simp only [OMA.S_mo_72584.tensorLieDerivative]
    linear_combination hm - hp - hq
  · simp only [OMA.S_mo_72584.tensorLieDerivative, Derivation.commutator_apply]
    ring
  · simp only [OMA.S_mo_72584.tensorLieDerivative, Derivation.commutator_apply]
    ring
