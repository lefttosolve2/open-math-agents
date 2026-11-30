import Mathlib

/-!
# Infinite stabilizers for lattice reflections on both unit quadrics

A. Pascal, answer to When do reflection groups act discretely on quadrics in
indefinite/semi-Riemannian situation?
https://mathoverflow.net/questions/72990/when-do-reflection-groups-act-discretely-on-quadrics-in-indefinite-semi-riemanni

For the diagonal unimodular lattice I₂,₂, each of Q = 1 and Q = -1 has a
point fixed by infinitely many distinct integral root reflections. Thus the
reflection group acts properly discontinuously on neither unit quadric.
-/

namespace OMA.S_mo_72990

abbrev Vec := ℝ × ℝ × ℝ × ℝ

def form (x y : Vec) : ℝ :=
  x.1 * y.1 + x.2.1 * y.2.1 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.2.2

def latticeVector (v : ℤ × ℤ × ℤ × ℤ) : Vec :=
  (v.1, v.2.1, v.2.2.1, v.2.2.2)

-- For Q(v) = sign = ±1, this is x ↦ x - (2 B(v,x) / Q(v)) v.
def unitReflection (sign : ℝ) (v x : Vec) : Vec :=
  let c := 2 * sign * form v x
  (x.1 - c * v.1, x.2.1 - c * v.2.1, x.2.2.1 - c * v.2.2.1, x.2.2.2 - c * v.2.2.2)

def fixingUnitReflections (x : Vec) : Set (Vec → Vec) :=
  {f | ∃ (root : ℤ × ℤ × ℤ × ℤ) (sign : ℝ),
    (sign = 1 ∨ sign = -1) ∧ form (latticeVector root) (latticeVector root) = sign ∧
    f = unitReflection sign (latticeVector root) ∧ f x = x}

theorem main : ∀ level : ℝ, (level = 1 ∨ level = -1) →
    ∃ x : Vec, form x x = level ∧ (fixingUnitReflections x).Infinite := by
  sorry

end OMA.S_mo_72990
