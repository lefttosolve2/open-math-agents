import Mathlib

/-!
# Does a Kloosterman sum composed with a rational function exhibit square root cancellation?

Source: https://mathoverflow.net/questions/290311
Credit: @bufoproover

Let F be a finite field, let e be a nontrivial complex-valued additive
character of F, and let χ be the quadratic character of F, viewed as
complex-valued. In characteristic two, χ is trivial on the nonzero elements.
Define KL(a,b) as the sum of e(ar + b/r) over nonzero r in F, and SL(a,b)
as the sum of χ(r)e(ar + b/r) over the same range. For nonzero a and b,
the classical bounds for these sums are of order |F|^(1/2).

Let R(t) be a rational function, with no nonconstancy or degree assumption.
For b ≠ 0, is the modulus of the sum of KL(R(t),b) over t in F away from
the poles of R at most C|F|, and/or does the corresponding bound hold
for SL(R(t),b)? Points with R(t) = 0 are included. The case in which the
reduced numerator and denominator both have degree two is of particular
interest, but the question is asked in general.

To keep R fixed as F varies, take R over a finite coefficient field K
and range over all finite fields F equipped with an embedding of K.
The poles in F are the zeros of the reduced denominator after extending
the coefficients along that embedding. For each R, at least one of the
two estimates is asked to hold with a positive constant C depending on
R but uniform in F, the embedding, e, and nonzero b.
-/

namespace OMA.S_mo_290311

open scoped BigOperators

noncomputable def kloostermanSum {F : Type} [Field F] [Fintype F]
    (e : AddChar F ℂ) (a b : F) : ℂ := by
  classical
  exact ∑ r ∈ (Finset.univ : Finset F).filter (fun r => r ≠ 0),
    e (a * r + b / r)

noncomputable def salieSum {F : Type} [Field F] [Fintype F]
    (e : AddChar F ℂ) (a b : F) : ℂ := by
  classical
  exact ∑ r ∈ (Finset.univ : Finset F).filter (fun r => r ≠ 0),
    ((quadraticChar F r : ℤ) : ℂ) * e (a * r + b / r)

def HasUniformBound {K : Type} [Field K] (R : RatFunc K)
    (S : ∀ (F : Type) [Field F] [Fintype F], AddChar F ℂ → F → F → ℂ) :
    Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type) [Field F] [Fintype F] (ι : K →+* F)
      (e : AddChar F ℂ), e ≠ 1 → ∀ b : F, b ≠ 0 →
        ‖∑ t ∈ (Finset.univ : Finset F).filter (fun t => R.denom.eval₂ ι t ≠ 0),
          S F e (RatFunc.eval ι t R) b‖ ≤ C * (Fintype.card F : ℝ)

theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (R : RatFunc K),
      HasUniformBound R (@kloostermanSum) ∨ HasUniformBound R (@salieSum) := by
  sorry

end OMA.S_mo_290311
