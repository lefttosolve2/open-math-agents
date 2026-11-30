import Mathlib

/-!
# Discriminant lower bound from S-class group p-rank

Source: https://mathoverflow.net/questions/306297/when-does-a-number-field-have-p-rank-greater-than-n
Credit: @ihor-sokoliuk

The finite primes in T are the primes of L above the finite places of S.
A rank of at least n means that the S-class group surjects onto (Z/p)^n.
Equivalently, an ordinary class group surjection kills the classes of all primes in T.
-/

namespace OMA.S_mo_306297

open scoped NumberField nonZeroDivisors
open NumberField

noncomputable def primeClass {L : Type*} [Field L] [NumberField L]
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) : ClassGroup (𝓞 L) :=
  ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr P.ne_bot⟩

def HasSRank (L : Type*) [Field L] [NumberField L]
    (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L))) (p n : ℕ) : Prop :=
  ∃ f : ClassGroup (𝓞 L) →* Multiplicative (Fin n → ZMod p),
    Function.Surjective f ∧ ∀ P ∈ T, f (primeClass P) = 1

theorem main :
    ∀ (L : Type*) [Field L] [NumberField L]
      (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L)))
      (p n : ℕ), p.Prime → HasSRank L T p n → p ^ n ≤ (discr L).natAbs := by
  sorry

end OMA.S_mo_306297
