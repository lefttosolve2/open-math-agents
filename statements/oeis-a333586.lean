import Mathlib

/-!
# A333586: Skewes numbers for prime n-tuples p1, p2, ..., pn, with p2 - p1 = 2.

Source: https://oeis.org/A333586
Credit: @ewre324

The OEIS definition is made precise by the phrasing of the companion sequence A210439
(Kourbatov): a(n) is the least prime p1 starting an n-tuple of consecutive primes
p1 < p2 < ... < pn, of minimal span pn - p1, with first gap p2 - p1 = 2, at which for the
first time the number of such tuples with first prime at most p1 exceeds the Hardy-Littlewood
prediction C_n * Li_n(p1), where C_n is the singular series of the tuple pattern and
Li_n(x) = the integral from 2 to x of dt / (log t)^n. When several minimal-span patterns
with first gap 2 exist, the one with the lexicographically earliest gap sequence is used.

The values below are the six published terms a(2), ..., a(7).
-/

noncomputable section

namespace OMA.S_oeis_a333586

open scoped BigOperators IntervalIntegral

/-- Number of distinct residue classes modulo p met by the offsets in H. -/
def residueCount (H : Finset ℕ) (p : ℕ) : ℕ :=
  (H.image (fun h => h % p)).card

/-- Hardy-Littlewood admissibility: for every prime p, H misses a residue class mod p. -/
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → residueCount H p ≠ p

/-- Euler factor at p of the Hardy-Littlewood singular series of the pattern H. -/
def eulerFactor (H : Finset ℕ) (p : ℕ) : ℝ :=
  ((p : ℝ) / ((p : ℝ) - 1)) ^ (H.card - 1) *
    (((p : ℝ) - (residueCount H p : ℝ)) / ((p : ℝ) - 1))

/-- Hardy-Littlewood singular series of the pattern H, i.e. the constant C_n. -/
def singularSeries (H : Finset ℕ) : ℝ :=
  ∏' p : ℕ, if p.Prime then eulerFactor H p else 1

/-- Li_n(x) = the integral from 2 to x of dt / (log t)^n. -/
def Li (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, (1 / (Real.log t) ^ n)

/-- Gap sequence of H, read in increasing order of the offsets. -/
def gaps (H : Finset ℕ) : List ℕ :=
  List.zipWith (fun a b => b - a) (H.sort (· ≤ ·)) (H.sort (· ≤ ·)).tail

/-- Strict lexicographic order on lists of natural numbers. -/
def lexLt : List ℕ → List ℕ → Prop
  | [], l => l ≠ []
  | a :: as, l =>
      match l with
      | [] => False
      | b :: bs => a < b ∨ (a = b ∧ lexLt as bs)

/-- Span (diameter) of the pattern H. -/
def span (H : Finset ℕ) : ℕ :=
  H.sup (fun h => h)

/-- H is the chosen minimal-span pattern of n-tuples with first gap 2 and the
lexicographically earliest gap sequence. -/
def ChosenPattern (n : ℕ) (H : Finset ℕ) : Prop :=
  H.card = n ∧ 0 ∈ H ∧ 2 ∈ H ∧ Admissible H ∧
    (∀ H' : Finset ℕ, H'.card = n → 0 ∈ H' → 2 ∈ H' → Admissible H' →
      span H ≤ span H') ∧
    (∀ H' : Finset ℕ, H'.card = n → 0 ∈ H' → 2 ∈ H' → Admissible H' →
      span H' = span H → ¬ lexLt (gaps H') (gaps H))

/-- p is the first prime of an occurrence of the pattern H, and the primes in the
span of that occurrence are exactly p + h for h in H, i.e. they are consecutive primes. -/
def ConsecutiveOccurrence (H : Finset ℕ) (p : ℕ) : Prop :=
  (∀ h ∈ H, (p + h).Prime) ∧
    ∀ q ∈ Finset.Icc p (p + span H), q.Prime → q ∈ H.image (fun h => p + h)

/-- Number of occurrences of the pattern H whose first prime is at most x. -/
noncomputable def tupleCount (H : Finset ℕ) (x : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ≤ x ∧ ConsecutiveOccurrence H p}

/-- p is a prime starting an occurrence of the chosen n-tuple pattern at which the
Hardy-Littlewood difference first becomes positive. -/
def IsCrossing (n p : ℕ) : Prop :=
  ∃ H : Finset ℕ, ChosenPattern n H ∧ ConsecutiveOccurrence H p ∧
    (tupleCount H p : ℝ) > singularSeries H * Li n (p : ℝ)

theorem main :
    (IsCrossing 2 1369391 ∧ ∀ p, IsCrossing 2 p → 1369391 ≤ p) ∧
    (IsCrossing 3 87613571 ∧ ∀ p, IsCrossing 3 p → 87613571 ≤ p) ∧
    (IsCrossing 4 1172531 ∧ ∀ p, IsCrossing 4 p → 1172531 ≤ p) ∧
    (IsCrossing 5 21432401 ∧ ∀ p, IsCrossing 5 p → 21432401 ≤ p) ∧
    (IsCrossing 6 204540143441 ∧ ∀ p, IsCrossing 6 p → 204540143441 ≤ p) ∧
    (IsCrossing 7 7572964186421 ∧ ∀ p, IsCrossing 7 p → 7572964186421 ≤ p) := by
  sorry

end OMA.S_oeis_a333586
