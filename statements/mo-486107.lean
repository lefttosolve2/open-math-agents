import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Length
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Rat.Defs

/-!
# Multi-ideal Hilbert polynomial in a Noetherian local ring

Source: https://mathoverflow.net/questions/486107

Let `(A, m)` be a Noetherian local ring, let `I` be an `m`-primary ideal of `A` (i.e.
`I.radical = IsLocalRing.maximalIdeal A`), and let `J_1, ..., J_n` be ideals of `A`.
Following Bhattacharya, Teissier, and Trung-Verma, we prove that for all `n : Nat`,
the `A`-module length
  `l_A(I^{u_0} J_1^{u_1} ... J_n^{u_n} / I^{u_0 + 1} J_1^{u_1} ... J_n^{u_n})`
is finite and agrees with a multivariate polynomial `P(u_0, u_1, ..., u_n)` over `Q`
for all sufficiently large `u_0, u_1, ..., u_n`.
-/

namespace OMA.S_mo_486107

/-- The product of powers `I^{u_0} * J_1^{u_1} * ... * J_n^{u_n}` for a multi-index
`u : Fin (n + 1) -> Nat`. -/
def idealProd {A : Type*} [CommRing A] {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    (u : Fin (n + 1) → ℕ) : Ideal A :=
  I ^ (u 0) * ∏ i : Fin n, (J i) ^ (u i.succ)

/-- The quotient `A`-module `I^{u_0} J_1^{u_1} ... J_n^{u_n} / I^{u_0 + 1} J_1^{u_1} ... J_n^{u_n}`. -/
abbrev idealQuot {A : Type*} [CommRing A] {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    (u : Fin (n + 1) → ℕ) : Type _ :=
  (idealProd I J u) ⧸
    (Submodule.comap (Submodule.subtype (idealProd I J u))
      (idealProd I J (Function.update u 0 (u 0 + 1))))

/-- Multi-ideal Hilbert polynomial theorem: for any Noetherian local ring `(A, m)`,
any `m`-primary ideal `I` (`I.radical = m`), and any `n` ideals `J_1, ..., J_n` of `A`,
there exist a multivariate polynomial `P` in `n + 1` variables over `Q` and a threshold `N`
such that for every multi-index `u` with `u i >= N` for all `i`, the quotient module
`idealQuot I J u` has finite `A`-length equal to `P(u_0, ..., u_n)`. -/
theorem main :
    ∀ {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (n : ℕ) (I : Ideal A) (J : Fin n → Ideal A),
      I.radical = IsLocalRing.maximalIdeal A →
      ∃ (P : MvPolynomial (Fin (n + 1)) ℚ) (N : ℕ),
        ∀ u : Fin (n + 1) → ℕ, (∀ i : Fin (n + 1), N ≤ u i) →
          Module.length A (idealQuot I J u) ≠ ⊤ ∧
          ((Module.length A (idealQuot I J u)).toNat : ℚ) =
            MvPolynomial.eval (fun i : Fin (n + 1) => (u i : ℚ)) P := by
  sorry

end OMA.S_mo_486107
