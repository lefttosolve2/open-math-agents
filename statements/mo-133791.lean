import Mathlib

/-!
# Intersecting a finitely generated subalgebra of the fraction field with a localization

Source: https://mathoverflow.net/questions/133791
Credit: @aysms

Question (first bullet, as posed): let `R` be a commutative noetherian integral domain, `I` a
prime ideal of `R`, and `S` a finitely generated `R`-subalgebra of `Frac(R)`. Is `S ∩ R_I`
necessarily finitely generated as an `R`-algebra?

Conventions.
* `Frac(R)` is `FractionRing R`, and `R_I` is the localization at `I` seen inside it, i.e. the
  fractions `a / b` with `a, b ∈ R` and `b ∉ I`.
* `S ∩ R_I` is an `R`-subalgebra of `Frac(R)`; the statement asks for a finitely generated
  `R`-subalgebra whose underlying set is `S ∩ R_I` (such a subalgebra is unique).
* Only the first bullet is stated. The second and third bullets of the source are fallback
  questions asked only in case the first has a negative answer.
* The statement records the affirmative answer, as the question is posed.
-/

namespace OMA.S_mo_133791

universe u

/-- The localization `R_I` of `R` at the prime `I`, as a subset of `Frac(R)`. -/
def locAt (R : Type u) [CommRing R] [IsDomain R] (I : Ideal R) : Set (FractionRing R) :=
  {x | ∃ a b : R, b ∉ I ∧
    x = algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b}

theorem main :
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] (I : Ideal R), I.IsPrime →
      ∀ S : Subalgebra R (FractionRing R), S.FG →
        ∃ T : Subalgebra R (FractionRing R),
          (T : Set (FractionRing R)) = (S : Set (FractionRing R)) ∩ locAt R I ∧ T.FG := by
  sorry

end OMA.S_mo_133791
