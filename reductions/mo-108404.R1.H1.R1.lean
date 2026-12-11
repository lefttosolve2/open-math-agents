import OMAReductions.R_mo_108404_R1
import Mathlib

/-!
# Step `mo-108404.R1.H1.R1`: split off the zero module

`H1` of that reduction is the **commutative** case of Kaplansky's sixth conjecture: for a commutative semisimple
finite-dimensional Hopf algebra `H` over an algebraically closed field of characteristic zero and a simple module
`V`, one has `finrank k V ∣ finrank k H`.

The split is by whether `V` is the **zero module** (`finrank k V = 0`), and it is the dichotomy the classical proof
turns on:

* `H1` — `finrank k V = 0`: then `0 ∣ finrank k H` holds outright, and the `∣` relation needs nothing about `H`.
* `H2` — `finrank k V ≠ 0`: `V` is a **nonzero** simple module, so Schur's lemma applies — any `H`-linear
  endomorphism of `V` is scalar, and for commutative `H` every element acts `H`-linearly, so `H` acts by scalars;
  hence every line of `V` is a submodule and `finrank k V = 1`, giving `1 ∣ finrank k H`.

The two cases need different arguments (a trivial divisibility versus Schur plus simplicity), and they are
exhaustive and decidable. `main` supplies the case by `by_cases`. This is a reduction of `H1` of the parent,
orthogonal to the earlier file reducing its `H2` (the non-commutative open case).
-/

-- Reduction mo-108404.R1.H1.R1 of step mo-108404.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_108404_R1_H1_R1

/-- The zero-module case. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
    (∀ a b : H, a * b = b * a) →
    IsSimpleModule H V → Module.finrank k V = 0 → Module.finrank k V ∣ Module.finrank k H

/-- The nonzero case, where Schur's lemma gives `finrank k V = 1`. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
    (∀ a b : H, a * b = b * a) →
    IsSimpleModule H V → Module.finrank k V ≠ 0 → Module.finrank k V ∣ Module.finrank k H

theorem main : H1 → H2 → OMA.R_mo_108404_R1.H1 := by
  intro h1 h2 k fk ak cz H rng ha fdim ss V acg mh mk st hcomm hsimple
  by_cases hd : Module.finrank k V = 0
  · exact h1 k H V hcomm hsimple hd
  · exact h2 k H V hcomm hsimple hd

end OMA.R_mo_108404_R1_H1_R1
