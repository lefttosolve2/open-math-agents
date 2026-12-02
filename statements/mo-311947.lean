import Mathlib

/-!
# Explicit enumeration of bounded integer zeros requires super-polylogarithmic output

MathOverflow 311947 asks for a method that lists all normalized nonzero-coordinate
integer zeros of a full-row-rank system of homogeneous forms, with running time
polylogarithmic in q = binom(n+d,d) times the maximum absolute coefficient.
The dependence on n and d may be exponential. We give a negative answer by an
output-size lower bound with n = d = 3 and r = 4 fixed. For arbitrarily large q
there are more distinct solutions than any proposed polynomial in its bit length,
even when *all* normalized integral solutions have height strictly below q.
Listing each point costs at least one output operation.

There are twenty cubic monomials in four variables. Sixteen have the unique
form X_i X_j² (including cubes); the other four are squarefree and are indexed
by their missing variable. Thus a table on these columns is exactly the usual
coefficient vector, with no repeated monomials.

Source: https://mathoverflow.net/questions/311947
-/

namespace OMA.S_mo_311947

abbrev Column := (Fin 4 × Fin 4) ⊕ Fin 4
abbrev CoeffTable := Fin 4 → Column → ℤ
abbrev Point := Fin 4 → ℤ

/-- Evaluation in the twenty monomials of total degree three. -/
def evalRow (a : Column → ℤ) (x : Point) : ℤ :=
  (∑ i : Fin 4, ∑ j : Fin 4, a (.inl (i, j)) * x i * x j ^ 2) +
  ∑ j : Fin 4, a (.inr j) * ∏ i ∈ Finset.univ.erase j, x i

/-- Linear independence of the four coefficient rows over the rationals. -/
def FullRowRank (A : CoeffTable) : Prop :=
  ∀ c : Fin 4 → ℚ, (∀ m, (∑ i, c i * (A i m : ℚ)) = 0) → ∀ i, c i = 0

/-- The original height parameter with binom(3+3,3) = 20. -/
def inputQ (A : CoeffTable) : ℕ :=
  20 * Finset.univ.sup (fun i => Finset.univ.sup (fun m => (A i m).natAbs))

def IsSolution (A : CoeffTable) (x : Point) : Prop :=
  x 0 = 1 ∧ (∀ i, x i ≠ 0) ∧ ∀ i, evalRow (A i) x = 0

/-- Arbitrarily large full-rank inputs with more solutions than the proposed
output budget, for every coefficient and degree of that budget. -/
theorem main :
    ∀ C k q₀ : ℕ, ∃ A : CoeffTable,
      FullRowRank A ∧ q₀ ≤ inputQ A ∧
      (∀ x, IsSolution A x → ∀ i, (x i).natAbs < inputQ A) ∧
      ∃ S : Finset Point, (∀ x ∈ S, IsSolution A x) ∧
        C * (Nat.log2 (inputQ A) + 1) ^ k < S.card := by
  sorry

end OMA.S_mo_311947
