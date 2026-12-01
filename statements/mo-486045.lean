import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Effect of coefficient restrictions on Galois group probabilities

Source: https://mathoverflow.net/questions/486045
Credit: @sachii-z

The question asks for a limiting proportion with arbitrary fixed sets of allowed
integer coefficients, including omission of the full cycle. To settle existence
in this generality it suffices to use degree two, the full cycle (a transposition),
and the fixed middle coefficient zero. The independent variable is the usual
coefficient height, with the uniform counting measure at that height.
-/

namespace OMA.S_mo_486045

open Filter Polynomial
open scoped Topology

noncomputable def quadratic (a : ℤ) : Polynomial ℚ := X ^ 2 + C (a : ℚ)

/-- On two distinct roots the only nonidentity permutation is a transposition.
Omission means that every element of the actual Galois group fixes every root. -/
def Omits (a : ℤ) : Prop :=
  ∀ g : (quadratic a).Gal, ∀ z : (quadratic a).rootSet (quadratic a).SplittingField,
    g z.val = z.val

noncomputable def box (S : Set ℤ) (H : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun a => a ∈ S)

noncomputable def omitted (S : Set ℤ) (H : ℕ) : Finset ℤ := by
  classical
  exact (box S H).filter Omits

noncomputable def ratio (S : Set ℤ) (H : ℕ) : ℝ :=
  ((omitted S H).card : ℝ) / (box S H).card

noncomputable def prefixCount (A : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun k => k ∈ A).card

/-- Even among families with identical counts at every square height, the
numerators can realize the prefix counts of an arbitrary subset of the naturals.
In particular a fixed infinite coefficient set can give no limiting proportion. -/
theorem main :
    (∀ A : Set ℕ, ∃ S : Set ℤ, ∀ N : ℕ,
      (box S (N ^ 2)).card = N ∧ (omitted S (N ^ 2)).card = prefixCount A N) ∧
    ∃ S : Set ℤ, S.Infinite ∧ ¬ ∃ L : ℝ, Tendsto (ratio S) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_486045
