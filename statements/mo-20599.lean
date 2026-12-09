import Mathlib

/-!
# Permanence of regularity in 'generalised' semistable models

Source: https://mathoverflow.net/questions/20599

Given a regular commutative ring `A`, an element `t ∈ A`, a positive integer `n`, and positive
integer exponents `e₁, ..., eₙ`, consider the generalised semistable model
`S := A[X₁, ..., Xₙ] / (X₁^{e₁} ⋯ Xₙ^{eₙ} - t)`.

We state the complete necessary and sufficient criterion for `S` to be a regular ring:
1. (Special locus `t ∈ p`) Either `n = 1` and `e₁ = 1` (in which case `S ≃+* A`), or for every
   prime ideal `p` of `A` containing `t`, the image of `t` in `A_p` does not lie in `m_p²`.
2. (Generic locus `t ∉ p`) For every prime ideal `p` of `A` not containing `t`, every prime number
   `q` dividing `gcd(e₁, ..., eₙ)` with `(q : A) ∈ p`, and every `a ∈ A_p`, the element `t - a^q`
   in `A_p` does not lie in `m_p²` (i.e., `t mod m_p²` is not a `q`-th power in `A_p / m_p²`).
-/

namespace OMA.S_mo_20599

universe u

/-- The generalised semistable model `A[X₁, ..., Xₙ] / (X₁^{e₁} ⋯ Xₙ^{eₙ} - t)`. -/
abbrev GenSemistableModel {A : Type u} [CommRing A] (t : A) {n : ℕ} (e : Fin n → ℕ) : Type u :=
  MvPolynomial (Fin n) A ⧸
    Ideal.span ({(∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t} :
      Set (MvPolynomial (Fin n) A))

/-- Exact regularity criterion for `GenSemistableModel t e` over a regular ring `A`. -/
def RegularityCondition {A : Type u} [CommRing A] (t : A) {n : ℕ} (e : Fin n → ℕ) : Prop :=
  ((n = 1 ∧ ∀ i : Fin n, e i = 1) ∨
    ∀ (p : Ideal A) [p.IsPrime], t ∈ p →
      algebraMap A (Localization.AtPrime p) t ∉
        (IsLocalRing.maximalIdeal (Localization.AtPrime p)) ^ 2) ∧
  (∀ (p : Ideal A) [p.IsPrime], t ∉ p →
    ∀ q : ℕ, q.Prime → (q : A) ∈ p → q ∣ Finset.univ.gcd e →
      ∀ a : Localization.AtPrime p,
        algebraMap A (Localization.AtPrime p) t - a ^ q ∉
          (IsLocalRing.maximalIdeal (Localization.AtPrime p)) ^ 2)

theorem main :
    ∀ (A : Type u) [CommRing A] [IsRegularRing A] (t : A) (n : ℕ), 0 < n →
      ∀ (e : Fin n → ℕ), (∀ i : Fin n, 0 < e i) →
        (IsRegularRing (GenSemistableModel t e) ↔ RegularityCondition t e) := by
  sorry

end OMA.S_mo_20599
