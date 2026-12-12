import Mathlib

/-!
# Testing the degrees of projective components

Source: https://mathoverflow.net/questions/495035 (Arno Fehm)
Credit: @asternberg

Here are certificates for a finite decision procedure and an explicit
all-partitions family. In characteristic zero the question imposes
equality in the degree bound. First eliminate all linear forms. If c
is the remaining codimension, saturating the product bound forces
exactly c nonlinear forms. Use the initial c entries in a decreasing
list of their degrees for the Bézout bound. A complete intersection
now suffices. Its Chow polynomial is the resultant with m+1 variable
hyperplanes. Prescribe a factorization into forms of block degrees δᵢ.
Coefficient matching gives equations S. Exclude zero forms, proportional
pairs and reducible factors by the closed bad loci Bᵢ (images of
multiplication on the product of projective coefficient spaces).
The radical test below makes this a finite ideal-membership criterion.

For type (2,b) over ℂ and m≥1, every partition of 2b is attainable.
The explicit list gives bidegrees on ℙ¹ × ℙ¹. Each pair has both
entries positive or is a ruling. Add cone coordinates for m>1.

Over 𝔽_p enumerate the input equations. For each candidate, a geometric
component orbit of length j contributes j fixed components over the
extension of degree r exactly when j divides r. Here D bounds the
total number of geometric components by Bézout. The D tests recover
the entire list of least extension degrees. All components are
already defined over the extension of degree D!.
-/

namespace OMA.S_mo_495035

open MvPolynomial

def split : List ℕ → List (ℕ × ℕ)
  | [] => []
  | d :: ds =>
    let t := (d+ds.sum)/2 - ds.sum/2
    (t,d-t) :: split ds

def fixed (ds : List ℕ) (r : ℕ) : ℕ := ∑ j ∈ r.divisors, j * ds.count j

theorem main :
    (∀ (d : List ℕ) (c : ℕ), (∀ a ∈ d, 2 ≤ a) → c ≤ d.length →
      d.prod ≤ (d.take c).prod → c = d.length) ∧
    (∀ (σ ι : Type) [Finite σ] [Fintype ι] (S : Finset (MvPolynomial σ ℚ))
        (B : ι → Finset (MvPolynomial σ ℚ)),
      (∃ x : σ → ℂ, (∀ f ∈ S, aeval x f = 0) ∧ ∀ i, ∃ f ∈ B i, aeval x f ≠ 0) ↔
      ∃ g : ι → MvPolynomial σ ℚ, (∀ i, g i ∈ B i) ∧
        (∏ i, g i) ∉ (Ideal.span (S : Set (MvPolynomial σ ℚ))).radical) ∧
    (∀ (ds : List ℕ) (b : ℕ), (∀ d ∈ ds, 0 < d) → ds.sum = 2*b →
      ((split ds).map (fun x => x.1+x.2) = ds ∧
       ((split ds).map Prod.fst).sum = b ∧ ((split ds).map Prod.snd).sum = b ∧
       ∀ x ∈ split ds, (0 < x.1 ∧ 0 < x.2) ∨ x = (1,0) ∨ x = (0,1))) ∧
    ∀ (D : ℕ) (u v : List ℕ), (∀ i ∈ u, 0 < i) → (∀ i ∈ v, 0 < i) →
      u.sum ≤ D → v.sum ≤ D →
      (∀ i ∈ u, i ∣ D.factorial) ∧
      ((∀ r, 1 ≤ r → r ≤ D → fixed u r = fixed v r) ↔ u.Perm v) := by
  sorry

end OMA.S_mo_495035
