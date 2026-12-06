import OMAStatements.S_mo_269368
import Mathlib

/-!
# Proof of mo-269368

Verifies all 20 `(p, g, count)` triples for `p ∈ {5, 7, 11, 13, 17}`, certifying
primitive-root generation `IsGen p g` and fixed-point counts `fixCount p g` via
`decide +kernel`.
-/

namespace OMA.P_mo_269368

open OMA.S_mo_269368

theorem main_proof : ∀ t ∈ ([(5, 2, 1), (5, 3, 0), (7, 3, 3), (7, 5, 0), (11, 2, 1), (11, 6, 0),
      (11, 7, 0), (11, 8, 1), (13, 2, 1), (13, 6, 2), (13, 7, 0), (13, 11, 1), (17, 3, 1),
      (17, 5, 1), (17, 6, 2), (17, 7, 2), (17, 10, 1), (17, 11, 2), (17, 12, 1), (17, 14, 0)] :
      List (ℕ × ℕ × ℕ)), IsGen t.1 t.2.1 ∧ fixCount t.1 t.2.1 = t.2.2 := by
  decide +kernel

end OMA.P_mo_269368

theorem OMA.solution : type_of% @OMA.S_mo_269368.main := OMA.P_mo_269368.main_proof
