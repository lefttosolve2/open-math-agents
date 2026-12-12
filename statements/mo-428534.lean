import Mathlib

/-!
# Recognizing a projective-line bundle from a candidate system
Source: https://mathoverflow.net/questions/428534 (user489668)
Credit: @asternberg

Use the map of a generated linear system and take Stein factorization.
In relative dimension one, with smooth base and source and equidimensional
fibres, it suffices that a relatively ample line bundle gives Hilbert
polynomial m+1 on a general geometric fibre. Flatness transmits it.
The degree sum with generic multiplicities forces a single reduced
component. The genus of its normalization plus the length of the
normalization defect is zero. We verify these tests and the evaluation
determinant that makes the rank-two system separate every pair.
-/
namespace OMA.S_mo_428534
theorem main :
    (∀ (ι : Type) [Fintype ι] (e d : ι → ℕ) (g δ : ℕ) (χ : ℤ),
      (∀ i, 0 < e i) → (∀ i, 0 < d i) →
      (∀ m : ℤ, m*(↑(∑ i, e i*d i):ℤ)+χ = m+1) →
      ((∑ i, e i*d i) = 1 → χ = 1-(g:ℤ)-δ) →
      g=0 ∧ δ=0 ∧ ∃ i, e i=1 ∧ d i=1 ∧ ∀ j, j=i) ∧
    ∀ (R : Type) [CommRing R] (a b c d x y z w : R),
      (a*x+b*y)*(c*z+d*w)-(a*z+b*w)*(c*x+d*y) =
         (a*d-b*c)*(x*w-z*y) := by
  sorry
end OMA.S_mo_428534
