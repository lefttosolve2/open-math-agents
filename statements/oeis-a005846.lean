import Mathlib

/-!
# A005846: Primes of the form k^2 + k + 41.

Source: https://oeis.org/A005846
Credit: @XAventurine

The source comment formalized here is T. D. Noe's correction:
"Contrary to the last comment, Mollin's Theorem 2.1 shows that any A is possible
if the Prime k-tuples Conjecture is assumed."

The immediately preceding comment says that for the polynomial n^2 + n + B the
maximum run length is A = 39 at B = 41. The standard reading of Noe's remark,
matching Mollin's theorem, is therefore: under the Prime k-tuples Conjecture,
for every run length A there exists B such that n^2 + n + B is prime for all
0 <= n <= A.

This file only states the problem. The body of `main` stays `sorry`; the current
Left to Solve step is formalization, not proof.
-/

namespace OMA.S_oeis_a005846

/-- A finite set of shifts is admissible when, for every prime p, some residue
class avoids all of the forbidden residues -h. -/
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ H, ¬ p ∣ r + h

/-- The Prime k-tuples Conjecture in its qualitative form: every admissible
finite set of shifts has infinitely many simultaneous prime translates. -/
def PrimeKTuplesConjecture : Prop :=
  ∀ H : Finset ℕ,
    Admissible H →
      Set.Infinite {n : ℕ | ∀ h ∈ H, (n + h).Prime}

/-- Under the Prime k-tuples Conjecture, every run length A is possible: there
exists B such that n^2 + n + B is prime for all 0 <= n <= A. -/
theorem main :
    PrimeKTuplesConjecture →
      ∀ A : ℕ, ∃ B : ℕ,
        ∀ n : ℕ, n ≤ A → (n ^ 2 + n + B).Prime := by
  sorry

end OMA.S_oeis_a005846
