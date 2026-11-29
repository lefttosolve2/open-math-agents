import Mathlib

/-!
Sundaram, arXiv:2006.13367, Conjectures 1 and 2, in character form.
The character of the reflection representation is the number of fixed
letters minus one. Equation (5.4) gives the reduced homology character
by alternating rank selection, and Equations (5.1)–(5.3) compute each
chain character in this variable.

The determinant below is the alternating rank-selection polynomial. If the
selected ranks are r₁ < ... < rₙ, its row ranks are 0,r₁,...,rₙ₋₁ and its
column ranks are r₁,...,rₙ. The usual transition from a to b is the sum
over a ≤ j ≤ b of choose(b,j) X^(b-j), or zero if b < a. In the final
column remove the j = b term. Expanding along the first column gives
the two terms for including and omitting the first rank, with their
opposite signs. The size-one determinant is the transition minus 1.
Thus this determinant is the alternating sum in (5.4).
For Conjecture 2, the character with Frobenius characteristic
h_(|A|-j) h_1^j counts ordered j-tuples of distinct fixed letters.
-/

open scoped BigOperators
open Finset Polynomial

namespace OMA.S_arxiv_2006_13367

noncomputable def pascalWeight (a b : ℕ) : ℤ[X] :=
  monomial (b-a) (b.choose a : ℤ)

noncomputable def homologyPolynomial {n : ℕ} (b : Fin (n+2) → ℕ) : ℤ[X] :=
  Matrix.det (Matrix.of fun (i j : Fin (n+1)) =>
    ∑ a ∈ Ico (b i.castSucc) (b (Fin.last (n+1))), pascalWeight a (b j.succ))

def fixedLetters {A : Type*} [Fintype A] [DecidableEq A] (g : Equiv.Perm A) : ℕ :=
  (univ.filter (fun i => g i = i)).card

theorem main : ∀ (n : ℕ) (ranks : Fin (n+2) → ℕ), StrictMono ranks → ranks 0 = 0 →
    ∀ (A : Type) [Fintype A] [DecidableEq A], 2 ≤ Fintype.card A →
    (∃ c : ℕ →₀ ℕ, c 0 = 0 ∧ ∀ g : Equiv.Perm A,
      (homologyPolynomial ranks).eval ((fixedLetters g : ℤ)-1) =
        c.sum (fun j d => (d : ℤ) * (((fixedLetters g : ℤ)-1)^j))) ∧
    (∃ c : Multiset ℕ, (∀ j ∈ c, 2 ≤ j ∧ j ≤ Fintype.card A) ∧ ∀ g : Equiv.Perm A,
      (homologyPolynomial ranks).eval ((fixedLetters g : ℤ)-1) +
        (-1 : ℤ) ^ (n+1) * ((fixedLetters g : ℤ)-1) =
        (c.map (fun j => ((fixedLetters g).descFactorial j : ℤ))).sum) := by
  sorry

end OMA.S_arxiv_2006_13367
