import Mathlib

/-!
# Tangent stratification of prime-square exponential sums

Source: https://mathoverflow.net/questions/330263 (Stanley Yao Xiao)
Credit: @asternberg

Use h modulo p for the exceptional loci. The estimate is simultaneous
for every frequency above that residue modulo p².

Write A for the liftable residue points of V. Over a point x in A the
lifts are a chosen lift plus p times the Zariski tangent space T(x).
Thus the linear exponential sum modulo p² is exactly the double sum
below, where w(x) is the phase at that chosen lift. We allow arbitrary
weights of absolute value at most one. No smoothness or equidimensionality
of V is required.

We give a universal majorant, its exact total mass over frequencies,
and a dimension-stratified estimate. 'fiber' counts points with tangent
dimension e annihilated by h. On stratum j take the incidence fiber
dimension at most d+j-1-e, imposing emptiness for negative bounds.
The point-count form is p^e times the fiber count at most C p^(d+j-1).

For a fixed locally closed scheme these conditions hold off closed sets
of dimension at most n-j. Indeed on a constant tangent dimension e
stratum the annihilator incidence has dimension at most d+n-e. A fiber
of dimension at least d+j-e therefore occurs in dimension at most n-j.
The PR gives the spreading-out argument, including vertical primes.
This is the standard external dimension and point-count input to the
formal finite theorem. For q=p² the output exponent is q^((d+j-1)/2).
-/

namespace OMA.S_mo_330263
open Finset
open scoped Classical
noncomputable section

abbrev V (p n : ℕ) := Fin n → ZMod p
abbrev Space (p n : ℕ) := Submodule (ZMod p) (V p n)
variable {p n : ℕ} [Fact p.Prime]

def pairing (h t : V p n) := ∑ i, h i*t i
def ann (W : Space p n) (h : V p n) := ∀ t : W, pairing h t.val = 0
def rk (W : Space p n) := Module.finrank (ZMod p) W
def cost (W : Space p n) (h : V p n) := if ann W h then p^(rk W) else 0
def budget (A : Finset (V p n)) (T : V p n → Space p n) (h : V p n) :=
  ∑ x ∈ A, cost (T x) h
def fiber (A : Finset (V p n)) (T : V p n → Space p n) (h : V p n) (e : ℕ) :=
  A.filter fun x => rk (T x) = e ∧ ann (T x) h

def exponential (A : Finset (V p n)) (T : V p n → Space p n) (h : V p n)
    (w : V p n → ℂ) :=
  ∑ x ∈ A, ∑ t : T x, w x * ZMod.stdAddChar (pairing h t.val)

theorem main :
    ∀ (p n : ℕ) [Fact p.Prime] (A : Finset (V p n)) (T : V p n → Space p n),
    (∑ h, budget A T h) = A.card * p^n ∧
    (∀ L : ℕ, (univ.filter fun h => L ≤ budget A T h).card * L ≤ A.card * p^n) ∧
    ∀ (h : V p n) (w : V p n → ℂ), (∀ x ∈ A, ‖w x‖ ≤ 1) →
    ‖exponential A T h w‖ ≤ (budget A T h:ℝ) ∧
    budget A T h = ∑ e ∈ range (n+1), (fiber A T h e).card * p^e ∧
    ∀ d j C : ℕ, (∀ e ≤ n, (fiber A T h e).card * p^e ≤ C*p^(d+j-1)) →
      ‖exponential A T h w‖ ≤ (((n+1)*C*p^(d+j-1) : ℕ):ℝ) := by
  sorry
end
end OMA.S_mo_330263
