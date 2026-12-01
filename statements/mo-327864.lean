import Mathlib

/-!
# Fifth-root Fourier families and the proposed block-size classification

Source: https://mathoverflow.net/questions/327864
Credit: @jaredwilder

READING CHOICES:
- The original question quantifies over a prime p and complex n by n matrices A_i with A_i ^ p equal to the identity.
- The Fourier transform uses the primitive root exp (2 pi i / p), the factor 1 / sqrt p, and i,j from 0 to p-1.
- The author explicitly proposes simultaneous blocks of size p for all A_i, up to exchanging matrix roles.
- Such a decomposition necessarily requires p to divide n. The main statement captures this necessary dimension consequence of the proposed classification, not a stronger characterization.
- Finite dimension n is positive. No positivity, commutativity, or other unmentioned restrictions on matrices are inserted.
- A disproof provides a family meeting all the original algebraic premises but with p not dividing n.
- The source proposes the block structure tentatively; this formalizes and tests that explicit proposed consequence.
-/

namespace OMA.S_mo_327864

noncomputable def omega (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

noncomputable def fourier (p n : ℕ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℂ) (j : Fin p) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((1 : ℂ) / ((Real.sqrt p : ℝ) : ℂ)) •
    ∑ i : Fin p, (omega p) ^ (i.val * j.val) • A i

/-- Proposed necessary dimension condition for a Fourier-compatible family
of p-th root matrices: the author's proposed p-by-p blocks force p | n. -/
theorem main :
    ∀ (p n : ℕ), p.Prime → 0 < n →
      ∀ A : Fin p → Matrix (Fin n) (Fin n) ℂ,
        (∀ i : Fin p, A i ^ p = 1) →
        (∀ j : Fin p, fourier p n A j ^ p = 1) →
        p ∣ n := by
  sorry

end OMA.S_mo_327864
