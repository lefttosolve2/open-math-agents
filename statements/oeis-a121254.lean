import Mathlib

/-!
# A121254: Number of conjugated cycles composed of six carbons in (n,n)-nanotubes in terms of the number of naphthalene units.

Source: https://oeis.org/A121254
Credit: @Salofe

The conjecture, quoted verbatim from the entry:
"Conjecture: a(n)=6a(n-1)-11a(n-2)+6a(n-3)-a(n-4)=4*A117202(n).
G.f.: 4*x*(1-2*x+2*x^2)/(x^2-3*x+1)^2. [From R. J. Mathar, Mar 18 2009]"

Formalization notes:
* The entry counts conjugated circuits of six carbons in the periodic strip of `n` naphthalene
  units of an `(n,n)`-nanotube (Lukovits and Janezic, Table 2, doi 10.1021/ci034240k). We use the
  transfer model of the strip already used by the merged statement of the companion sequence
  A121255 (ten carbons, statements/oeis-a121255.lean): the definitions `Rail`, `Pair`, `upper`,
  `lower`, `outgoing`, `pair`, `first`, `second`, `rung`, `cost`, `slice`, `unitSteps`, `walks`
  and `circuits` below are copied unchanged from that statement, and only the length changes
  from ten to six. Each transverse cut records the two rail occupancies of each of two perfect
  matchings; a unit (one naphthalene unit) consists of two slices whose rail pairs have lengths
  one and three, then three and one; the rung is forced by covering its two vertices once.
  Closed walks of `n` units enumerate ordered pairs of perfect matchings of the strip by the length
  of their symmetric difference, and a symmetric difference of length six is one alternating
  circuit of six carbons. So `a n = circuits n 6`.
* This reading reproduces the data: a brute-force evaluation of `circuits n 6` (done in Python,
  following the definitions literally) gives 4, 16, 60, 208, 680, 2136, 6524, 19520, 57492,
  167240, 481624, 1375536 for n = 1..12, all twelve terms of the entry (offset 1).
* `A117202 n` is the binomial transform of `n * F(n)` (the name of A117202):
  `Sum_{k=0..n} C(n,k) * k * F(k)`, with `F = Nat.fib`.
* The recurrence has no stated range; it is stated for every `n ≥ 5`, where all four indices are
  terms of the entry (`n - 4 ≥ 1`). The identity `a(n) = 4*A117202(n)` is stated for every term,
  `n ≥ 1`. Both are stated in `ℤ`.
* The g.f. is the ordinary one, `Sum_{n ≥ 1} a(n) x^n`, stated as an identity of formal power series
  over `ℤ` with the denominator `(x^2 - 3x + 1)^2 = (1 - 3x + x^2)^2` cleared; the coefficient of
  `x^0` is set to 0 (the entry starts at n = 1).
-/

namespace OMA.S_oeis_a121254

open Finset

abbrev Rail := Fin 4

abbrev Pair := Fin 16

def upper (i : Rail) : Bool := i.val%2==1

def lower (i : Rail) : Bool := i.val/2==1

def outgoing (i : Rail) : List Rail :=
  if i=0 then [0,3] else [⟨3-i.val,by omega⟩]

def pair (a b : Rail) : Pair := ⟨4*a.val+b.val,by omega⟩

def first (s : Pair) : Rail := ⟨s.val/4,by omega⟩

def second (s : Pair) : Rail := ⟨s.val%4,by omega⟩

def rung (i j : Rail) : Bool := i==0 && j==0

def cost (phase : Bool) (a b c d : Rail) : ℕ :=
  (rung a c != rung b d).toNat +
    (upper c != upper d).toNat * (if phase then 3 else 1) +
    (lower c != lower d).toNat * (if phase then 1 else 3)

def slice (phase : Bool) (s : Pair) : List (Pair × ℕ) :=
  (outgoing (first s)).flatMap fun c =>
    (outgoing (second s)).map fun d => (pair c d,cost phase (first s) (second s) c d)

def unitSteps (s : Pair) : List (Pair × ℕ) :=
  (slice false s).flatMap fun u => (slice true u.1).map fun v => (v.1,u.2+v.2)

def walks (n : ℕ) (s : Pair) : List (Pair × ℕ) :=
  match n with
  | 0 => [(s,0)]
  | n+1 => (unitSteps s).flatMap fun u => (walks n u.1).map fun v => (v.1,u.2+v.2)

def circuits (n d : ℕ) : ℤ :=
  ∑ s : Pair,((walks n s).count (s,d):ℤ)

/-- A121254(n): conjugated circuits of six carbons in the strip of `n` naphthalene units. -/
def a (n : ℕ) : ℤ := circuits n 6

/-- A117202(n): the binomial transform of `n * F(n)`. -/
def A117202 (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.choose k * (k * Nat.fib k)

open PowerSeries in
/-- Mathar's conjectures for A121254: the recurrence, the identity with A117202, and the g.f. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n → a n = 6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3) - a (n - 4)) ∧
    (∀ n : ℕ, 1 ≤ n → a n = 4 * (A117202 n : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - 3 * X + X ^ 2) ^ 2 =
      4 * X * (1 - 2 * X + 2 * X ^ 2) := by
  sorry

end OMA.S_oeis_a121254
