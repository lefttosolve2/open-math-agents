import Mathlib

/-!
# Natural partial-fraction basis of the rational function field `k(X)`

Source: https://mathoverflow.net/questions/32426
Credit: @pankajarm

What is stated:
The question claims that for any field `k`, the rational function field `k(X)` (`RatFunc k`)
admits an explicit `k`-vector space basis consisting of:
- the monomials `X ^ n` (`n : ℕ`), and
- the elementary partial fractions `X ^ m / f ^ (s + 1)`, where `f : Polynomial k` ranges over
  all monic irreducible polynomials over `k`, `s : ℕ`, and `m < f.natDegree`.

We state that this explicit family is `k`-linearly independent and spans `RatFunc k`.
Not stated here: the open-ended discussion asking for further examples of naturally occurring
vector spaces with explicit bases.
-/

namespace OMA.S_mo_32426

/-- Index type for the monomial and elementary partial-fraction basis of `RatFunc k`. -/
inductive BasisIdx (k : Type) [Field k]
  | poly (n : ℕ)
  | frac (f : Polynomial k) (hmonic : f.Monic) (hirr : Irreducible f)
      (s : ℕ) (m : Fin f.natDegree)

/-- The explicit basis vector of `RatFunc k` associated to an index in `BasisIdx k`. -/
noncomputable def basisVec (k : Type) [Field k] : BasisIdx k → RatFunc k
  | .poly n => RatFunc.X ^ n
  | .frac f _ _ s m => RatFunc.X ^ (m : ℕ) / (algebraMap (Polynomial k) (RatFunc k) f) ^ (s + 1)

theorem main :
    ∀ (k : Type) [Field k],
      LinearIndependent k (basisVec k) ∧
        Submodule.span k (Set.range (basisVec k)) = ⊤ := by
  sorry

end OMA.S_mo_32426
