import OMAReductions.R_mo_108404_R1
import Mathlib

/-!
# Step `mo-108404.R1.H2`: the faithfulness split (Kaplansky VI, non-commutative case)

`H2` of that reduction is Kaplansky's sixth conjecture for non-commutative semisimple Hopf algebras:
for a simple module `V` over such an `H`, `finrank k V ∣ finrank k H`.

The split is by **whether `V` is faithful**, and it is a genuine proof-strategy split rather than a
convenience:

* `H1` — `V` is **not** faithful. Then the action factors through a proper quotient `H ⧸ I`, so
  `dim V ∣ dim(H ⧸ I) ∣ dim H`, and the divisibility follows from the smaller Hopf algebra. This is the
  reduction step that handles every module whose annihilator is nonzero.
* `H2` — `V` is **faithful**. Then no proper quotient can be used, and the conjecture must be attacked
  directly: this is the case in which all known partial results (quasitriangular `H`, …) live.

Nothing is lost in the split: faithfulness is decidable for the module in hand, and the two cases cover
`H2` completely.
-/

-- Reduction mo-108404.R1.H2.R1 of step mo-108404.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_108404_R1_H2_R1

/-- The non-faithful case: the action factors through a proper quotient. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
    ¬ (∀ a b : H, a * b = b * a) →
    IsSimpleModule H V → ¬ FaithfulSMul H V → Module.finrank k V ∣ Module.finrank k H

/-- The faithful case: no proper quotient is available. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
    ¬ (∀ a b : H, a * b = b * a) →
    IsSimpleModule H V → FaithfulSMul H V → Module.finrank k V ∣ Module.finrank k H

theorem main : H1 → H2 → OMA.R_mo_108404_R1.H2 := by
  intro h1 h2 k fk ak cz H rng ha fdim ss V acg mh mk st hnc hsimple
  by_cases hf : FaithfulSMul H V
  · exact h2 k H V hnc hsimple hf
  · exact h1 k H V hnc hsimple hf

end OMA.R_mo_108404_R1_H2_R1
