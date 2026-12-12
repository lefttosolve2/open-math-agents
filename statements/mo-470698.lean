import Mathlib

/-!
# Fourier cube sums in the Schur basis

Source: https://mathoverflow.net/questions/470698
Credit: @treybeathard-jpg

We give a termwise conversion rule for the Schur question. Every symmetric
Fourier series on the n-torus is treated through all of its cube partial sums.
The identities hold before taking any limit, so there is no convergence
hypothesis on the Fourier series. The optional comparisons with other families
of special functions are outside this statement.

The torus uses turns and normalized Lebesgue measure. Frequencies in the cube
of radius K are represented by w in {0,...,2K}^n with K subtracted in each
coordinate. The partition in a Schur polynomial is written in increasing
order, the reverse of the usual order. The bialternant identity is a polynomial
identity, so the conversion also applies when some coordinates coincide.
-/

namespace OMA.S_mo_470698

open MeasureTheory MvPolynomial

abbrev Torus (n : ℕ) := UnitAddTorus (Fin n)

noncomputable def alt {n : ℕ} (b : Fin n → ℕ) : MvPolynomial (Fin n) ℂ :=
  (Matrix.of fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ b j).det

def SchurFamily {n : ℕ} (S : (Fin n → ℕ) → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ p, Monotone p → alt (fun i : Fin n => i.val) * S p = alt (fun i => p i + i.val)

noncomputable def shape {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : ℕ :=
  b (Tuple.sort b i) - i.val

/-- Sort the shifted exponents. Drop collisions and take the sign of
the sorting permutation for the remaining ordinary Schur polynomials. -/
noncomputable def straighten {n : ℕ} (S : (Fin n → ℕ) → MvPolynomial (Fin n) ℂ)
    (b : Fin n → ℕ) : MvPolynomial (Fin n) ℂ := by
  classical
  exact if Function.Injective b then
    ((Equiv.Perm.sign (Tuple.sort b) : ℤ) : MvPolynomial (Fin n) ℂ) * S (shape b)
  else 0

abbrev Box (n K : ℕ) := Fin n → Fin (2 * K + 1)

def freq {n K : ℕ} (w : Box n K) (i : Fin n) : ℤ := (w i).val - (K : ℤ)

theorem main : ∀ n : ℕ,
    (∀ b : Fin n → ℕ, Function.Injective b → Monotone (shape b)) ∧
    ∃ S : (Fin n → ℕ) → MvPolynomial (Fin n) ℂ, SchurFamily S ∧
      ∀ f : Torus n → ℂ, Integrable f →
      (∀ (e : Equiv.Perm (Fin n)) (t : Torus n), f (t ∘ e) = f t) →
      ∀ (K : ℕ) (z : Fin n → ℂ), (∀ i, z i ≠ 0) →
      (∑ w : Box n K, UnitAddTorus.mFourierCoeff f (freq w) * ∏ i, z i ^ freq w i) =
        (∏ i, z i ^ K)⁻¹ * ∑ w : Box n K, UnitAddTorus.mFourierCoeff f (freq w) *
          MvPolynomial.eval z (straighten S (fun i => (w i).val + i.val)) := by
  sorry

end OMA.S_mo_470698
