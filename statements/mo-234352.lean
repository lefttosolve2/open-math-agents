import Mathlib

/-!
# dt/dt_P is almost always a local unit in a global function field

Source: https://mathoverflow.net/questions/234352
Credit: @SirMacke

Let `K` be a global field of characteristic `p`, `t` a separating element of `K` (so `K/F(t)` is a
finite separable extension, `F` the constant field). For each place `P` of `K` let `t_P` be a prime
element at `P`. Claim (Artin–Tate): `v_P(dt/dt_P) = 0` for almost all places `P`.

Formalization choices:
* `K` is a finite separable extension of `Fq(t)` for a finite field `Fq ⊆ K` and `t`
  transcendental over `Fq`. These are exactly the global fields of characteristic `p` with a
  separating element `t`. Separability over `Fq(t)` is the same as separability over `F(t)`
  for the full constant field `F`, because `F(t)/Fq(t)` is separable (finite fields are perfect).
* A place `P` is a normalized discrete valuation, i.e. a surjective `v : Valuation K (WithZero (Multiplicative ℤ))`. Each place
  has exactly one such `v`. Every valuation of `K` is trivial on `Fq`, because its nonzero
  elements are roots of unity. Mathlib's convention is multiplicative: `v_P(x) = n` (additively)
  means `v x = WithZero.exp (-n)`, so `v_P(x) = 0` means `v x = 1`. A prime element `π` at `P` is
  an element with `v π = WithZero.exp (-1)`.
* `d/dt` is the unique `Fq`-derivation `D` of `K` with `D t = 1` (it exists because `t` is
  separating). Then `dt/dπ = 1 / D π`, so `v_P(dt/dπ) = 0` iff `v (D π) = 1`. `D` extends
  continuously to `K_P`, so this agrees with the derivative computed in the completion. Every
  prime element of `K_P` differs from one in `K` by a unit factor, and `v_P(dt/dt_P)` does not
  depend on which prime element is chosen. So taking `π ∈ K`, and asking for every such `π`,
  is the same as the source's statement for a fixed `t_P ∈ K_P`.
* "Almost all places" means all but finitely many.
-/

namespace OMA.S_mo_234352

open IntermediateField

theorem main :
    ∀ (Fq K : Type) [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] (t : K),
      Transcendental Fq t → FiniteDimensional Fq⟮t⟯ K → Algebra.IsSeparable Fq⟮t⟯ K →
      ∀ D : Derivation Fq K K, D t = 1 →
        {v : Valuation K (WithZero (Multiplicative ℤ)) | Function.Surjective v ∧
            ∃ π : K, v π = WithZero.exp (-1) ∧ v (D π) ≠ 1}.Finite := by
  sorry

end OMA.S_mo_234352
