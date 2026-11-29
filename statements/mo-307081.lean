import Mathlib

/-!
# Power series and roots of unity

Source: https://mathoverflow.net/questions/307081
Credit: @jaredwilder

READING CHOICES:
- Index the p-th roots of unity by Fin p; the index i represents exp(2*pi*I*i/p).
- Use the coherent power x_i^t = exp(2*pi*I*i*t/p). This is needed because a
  complex power requires a logarithm branch.
- The difference f(t) is the composition P(exp(2*pi*I*t/p)), where P is the
  rational-coefficient generating polynomial of the two index sets.
- The local exponential has nonzero derivative at t = 0, so the Taylor
  order of f at zero is exactly the multiplicity of 1 as a root of P.
- Since the question explicitly welcomes any information about possible k,
  we assert the unconditional necessary range 1 <= k < p, not an exhaustive
  classification of which intermediate values occur.
- Retain the source's odd-prime condition and its equal cardinality n.
- The multiplicity is computed over rationals, but equals the complex one.
-/

namespace OMA.S_mo_307081

noncomputable def genPoly (p : ℕ) (s : Finset (Fin p)) : Polynomial ℚ :=
  ∑ i ∈ s, Polynomial.X ^ i.val

theorem main :
    ∀ (p n : ℕ) (hp : Nat.Prime p) (hodd : Odd p)
      (X Y : Finset (Fin p)),
      X.card = n → Y.card = n → X ≠ Y →
      0 < Polynomial.rootMultiplicity (1 : ℚ) (genPoly p X - genPoly p Y) ∧
      Polynomial.rootMultiplicity (1 : ℚ) (genPoly p X - genPoly p Y) < p := by
  sorry

end OMA.S_mo_307081
