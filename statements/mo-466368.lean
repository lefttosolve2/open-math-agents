import Mathlib

/-!
# A digit algorithm for dyadic quadratic norms and optimal approximation
Source: https://mathoverflow.net/questions/466368 (Sebastian Monnet)
Credit: @asternberg

Work in the Henselian discrete valuation ring R of the input field,
with a finite residue field K of characteristic two. The chosen
uniformizer p has 2 associated to p^e. Every field parameter d is
represented by a fraction D/B. The norm of X+Y√d is X²−dY².
All fraction field equalities and congruences below are written with
denominators cleared. This includes nonintegral competitors.

After removing a square from D B, match the remaining unit to a square
one digit at a time, up to depth 2e. The resulting basis has norm form
x²+Txy+Py². The proof constructs this basis and verifies its conversion
to the original coordinates. For a ramified basis use the associated
uniformizer q=P. A lift at any representative requires a residue square
root before the break, one additive quadratic at the break and linear
equations above it. The other branch uses unit trace and linear lifts.
Thus 2e+1 digits suffice to decide, counting operations in local
arithmetic and the indicated residue-field solves, without backtracking.
-/

namespace OMA.S_mo_466368

variable {R K : Type} [CommRing R] [Field K]

def normQ (T P : R) (w : R × R) := w.1 ^ 2 + T*w.1*w.2 + P*w.2 ^ 2

def good (p T P a : R) (i : ℕ) (w : R × R) := p^i ∣ a - normQ T P w

def scale (ρ : R →+* K) (p T : R) (t : ℕ) : Prop :=
  ∀ i ≤ t, ∃ B D : R, 2 = p^((i+1)/2)*B ∧ T = p^(i/2+1)*D ∧
    ((if i%2 = 0 then ρ B else ρ D) ≠ 0 ↔ i = t)

def adjust (p : R) (t i : ℕ) (w : R × R) (c : R) : R × R :=
  let j := min i t
  let u := p^(j/2 + (i-j))*c
  if j%2 = 0 then (w.1 + u,w.2) else (w.1,w.2 + u)

/-- In the ramified case this holds at every current representative.
The rightmost equivalence excludes failure caused by an earlier greedy choice. -/
def stepLaw (ρ : R →+* K) (p T a : R) (t i : ℕ) (w : R × R) : Prop :=
  ∃ A B D : K,
    (A = if i ≤ t then 1 else 0) ∧ (B = 0 ↔ i < t) ∧
    (∀ c : R, good p T p a (i+1) (adjust p t i w c) ↔
      A*(ρ c)^2+B*ρ c = D) ∧
    ((∃ z, good p T p a (i+1) z) ↔ ∃ c : R, A*(ρ c)^2+B*ρ c = D) ∧
    (i ≠ t → ∃ c : R, A*(ρ c)^2+B*ρ c = D)

/-- For d = D/B in the fraction field, X = x/s and Y = y/s.
This is the equation a = X² − dY² with denominators cleared. -/
def isNorm (D B a : R) : Prop :=
  ∃ x y s : R, s ≠ 0 ∧ a*B*s^2 = B*x^2 - D*y^2

/-- Positive precision in the original basis. Both coordinates may be
required nonzero. The denominator in the congruence is essential. -/
def original (D B a p : R) (i : ℕ) (nonzero : Bool) : Prop :=
  ∃ x y s : R, s ≠ 0 ∧ (nonzero = true → x ≠ 0 ∧ y ≠ 0) ∧
    p^i*B*s^2 ∣ a*B*s^2 - (B*x^2-D*y^2)

/-- A solvable digit test at depth 2e+1 gives a norm modulo squares for
every successful witness and an actual preimage. Failure provides the
optimal depth and excludes every better pair, even with denominators. -/
def outcome (D B a p q T P : R) (e : ℕ) : Prop :=
  (∀ w, good q T P a (2*e+1) w → ∃ z, IsUnit z ∧ normQ T P w = a*z^2) ∧
  ((∃ w, good q T P a (2*e+1) w) ↔ isNorm D B a) ∧
  ((∃ w, good q T P a (2*e+1) w) ∨
    ∃ t : ℕ, 0 < t ∧ t ≤ 2*e ∧ (∃ w, good q T P a t w) ∧
      original D B a p t true ∧ ¬ original D B a p (t+1) false ∧
      ¬ ∃ w, good q T P a (t+1) w)

/-- Each digit is computed by a residue equation. For ramification a
quadratic with a linear term is needed only at the one break. -/
def digitPass (ρ : R →+* K) (a q T P : R) (e : ℕ) :=
  (P=q ∧ ∃ t : ℕ, 0 < t ∧ t ≤ 2*e ∧ scale ρ q T t ∧
      ∀ i w, good q T q a i w → stepLaw ρ q T a t i w) ∨
  (ρ T ≠ 0 ∧ (∃ x, ρ x ≠ 0 ∧ good q T P a 1 (x,0)) ∧
      ∀ i : ℕ, 0 < i → ∀ x y, ρ x ≠ 0 → good q T P a i (x,y) →
        ∃ r : K, (∀ c : R, good q T P a (i+1) (x,y+q^i*c) ↔ ρ c = r) ∧
          ∃ c : R, good q T P a (i+1) (x,y+q^i*c))

theorem main :
    ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [HenselianLocalRing R] [Field K] [Finite K] [CharP K 2],
    ∀ (ρ : R →+* K) (p : R) (e : ℕ), Irreducible p → Function.Surjective ρ →
      (∀ x, ρ x = 0 ↔ p ∣ x) → 0 < e → Associated (2:R) (p^e) →
      (∀ (d u : R) (j : ℕ), j < e → p^(2*j) ∣ d-u^2 →
        ∃ c : R, p^(2*j+1) ∣ d-(u+p^j*c)^2 ∧
          (∀ v, p^(2*j+1) ∣ d-v^2 → p^(j+1) ∣ v-(u+p^j*c)) ∧
          ((∃ v, p^(2*j+2) ∣ d-v^2) ↔ p^(2*j+2) ∣ d-(u+p^j*c)^2)) ∧
      ∀ (D B a : R), D ≠ 0 → B ≠ 0 → ρ a ≠ 0 →
        ∃ (g : R) (j : ℕ) (u T P q : R),
          g ≠ 0 ∧ j ≤ e ∧ Associated p q ∧
          D*B = g^2*(u^2-(p^j)^2*P) ∧ p^j*T=2*u ∧
          (∀ w : R × R, B*(g*(p^j*w.1+u*w.2))^2 - D*(B*w.2)^2 =
            B*(g*p^j)^2 * normQ T P w) ∧
          digitPass ρ a q T P e ∧ outcome D B a p q T P e := by
  sorry

end OMA.S_mo_466368
