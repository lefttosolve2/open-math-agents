import Mathlib

/-!
# Imaging capture boundaries for a second-order rational recurrence

Source: https://mathoverflow.net/questions/190940 (Aaron Golden)
Credit: @asternberg

Use the marked attracting-cycle locus in the second update. The two
suggested starting points differ by one step. Work in the affine chart
with genuine finite orbits, excluding division by zero. An attracting
cycle means a periodic point at which some return has derivative of
operator norm strictly less than 1/2. Taking multiples of the period
makes this the usual hyperbolic attraction condition. We ask for
convergence along a phase of that cycle.

For an exact image use finite algebraic trapping tests. The recursion
below propagates differences between two orbits and gives the tangent
recursion on the diagonal. Test the first N return times and entry times
up to N. A successful ball must avoid poles at intermediate steps, move
its center by less than a quarter radius and contract with factor under
one half. These are real polynomial tests with quantifiers at fixed N.

There is also a closed-form overlay. At a fixed point (s,s) we have
a=s² and the eigenvalues u,v satisfy the trace and determinant equations
below. The first two tests give the attracting-fixed-point region for
either sign of the square root, independently of the marked orbit.

The approximants are nested open sets. They exhaust the marked capture
set. On every closed disk the two-color test eventually gives exactly the
right answer about mixing. An open pixel meets the frontier precisely
when some smaller concentric closed disk eventually has both colors. No a priori iteration cutoff or equivalence to every
notion of stability of a complex surface map is assumed.
-/

namespace OMA.S_mo_190940
open Set Filter Metric
open scoped Topology
noncomputable section

abbrev State := ℂ × ℂ
def F (a : ℂ) (x : State) : State := ((a+x.1)/(1+x.2),x.1)
def mark (a : ℂ) : State := (-a,0)
def clear (a : ℂ) (p : ℕ) (x : State) :=
  ∀ j < p, 1+((F a)^[j] x).2 ≠ 0

def step (a : ℂ) (x y v : State) : State :=
  ((v.1-(F a y).1*v.2)/(1+x.2),v.1)
def linearPart (a : ℂ) (x y v : State) : ℕ → State
  | 0 => v
  | p+1 => step a ((F a)^[p] x) ((F a)^[p] y) (linearPart a x y v p)
def shrinks (a : ℂ) (p : ℕ) (x y : State) :=
  ∀ v ∈ closedBall (0:State) 1, ‖linearPart a x y v p‖ < 1/2

def captured : Set ℂ :=
  {a | ∃ n p : ℕ, 0 < p ∧ clear a n (mark a) ∧
    ∃ c, clear a p c ∧ (F a)^[p] c = c ∧ shrinks a p c c ∧
     (∀ i, clear a p (((F a)^[p])^[i] ((F a)^[n] (mark a)))) ∧
      Tendsto (fun i : ℕ => ((F a)^[p])^[i] ((F a)^[n] (mark a))) atTop (𝓝 c)}

def trap (a : ℂ) (n p : ℕ) (c : State) (r : ℝ) :=
  0 < r ∧ clear a n (mark a) ∧ dist ((F a)^[n] (mark a)) c < r ∧
  dist ((F a)^[p] c) c < r/4 ∧
  (∀ x ∈ closedBall c r, clear a p x) ∧
  ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, shrinks a p x y

def paint (N : ℕ) : Set ℂ :=
  {a | ∃ n ≤ N, ∃ p ≤ N, 0 < p ∧ ∃ c r, trap a n p c r}
def mixed (S : Set ℂ) (x : ℂ) (r : ℝ) :=
  (∃ z ∈ closedBall x r, z ∈ S) ∧ ∃ z ∈ closedBall x r, z ∉ S

theorem main :
    (∀ a, F a (mark a) = (0,-a)) ∧
    (∀ a s u v : ℂ, s^2 = a → (1+s)*(u+v)=1 → (1+s)*(u*v)=s →
      ((‖u‖ < 1 ∧ ‖v‖ < 1) ↔ 0 < s.re ∧ 0 < a.re+s.re)) ∧
    (∀ a s : ℂ, s^2 = a →
      (0 < a.re + |s.re| ↔ 0 < a.re ∨ 4*a.re^3*(a.re-1) < a.im^2)) ∧
    Monotone paint ∧ (∀ N, IsOpen (paint N)) ∧
    (⋃ N, paint N) = captured ∧
    ∀ x : ℂ, ∀ r : ℝ, 0 < r →
    (∀ᶠ N in atTop, mixed (paint N) x r ↔ mixed captured x r) ∧
    ((ball x r ∩ frontier captured).Nonempty ↔
      ∃ s : ℝ, 0 < s ∧ s < r ∧ ∀ᶠ N in atTop, mixed (paint N) x s) := by
  sorry

end
end OMA.S_mo_190940
