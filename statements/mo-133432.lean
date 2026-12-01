import Mathlib

/-!
# Differentials of characteristic coefficients and Steinberg coordinates

Source: https://mathoverflow.net/questions/133432
Credit: @marcusbuffett

The differential of each characteristic coefficient is a signed sum
of differentials of principal minors. The formula applies in particular
at a regular semisimple invertible matrix. For a complex simply connected
semisimple group, in the fundamental-character coordinates of the
Steinberg map, the torus differential is obtained by multiplying each
weight monomial by its linear weight on the logarithmic tangent vector.
The differential is zero in conjugacy directions. At a regular
semisimple element the torus and conjugacy directions give the differential
on the group, after conjugating the element into the split torus.
-/

namespace OMA.S_mo_133432

open Matrix
open scoped BigOperators

noncomputable def minorDifferential {ι : Type} [Fintype ι]
    (A H : Matrix ι ι ℂ) [DecidableEq ι] : ℂ :=
  ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i : ι, (∏ j ∈ Finset.univ.erase i, A (σ j) j) * H (σ i) i

theorem main :
    (∀ (n : ℕ) (A H : Matrix (Fin n) (Fin n) ℂ) (k : ℕ), k ≤ n →
      HasDerivAt (fun t : ℂ => ((A + t • H).charpoly).coeff (n - k))
        ((-1) ^ k * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          minorDifferential (A.submatrix Subtype.val Subtype.val : Matrix s s ℂ)
            (H.submatrix Subtype.val Subtype.val)) 0) ∧
    (∀ (r m : ℕ) (g : Fin r → ℂˣ) (v : Fin r → ℂ)
      (w : Fin m → Fin r → ℤ) (mult : Fin m → ℕ),
      HasDerivAt (fun t : ℂ => ∑ j, (mult j : ℂ) *
        ∏ i, ((g i : ℂ) * Complex.exp (t * v i)) ^ w j i)
        (∑ j, ((mult j : ℂ) * ∏ i, (g i : ℂ) ^ w j i) *
          ∑ i, (w j i : ℂ) * v i) 0) ∧
    (∀ (G : Type) [Group G] (χ : G → ℂ),
      (∀ g a, χ (g * a * g⁻¹) = χ a) →
      ∀ (γ : G) (g : ℂ → G),
        HasDerivAt (fun t => χ (g t * γ * (g t)⁻¹)) 0 0) := by
  sorry

end OMA.S_mo_133432
