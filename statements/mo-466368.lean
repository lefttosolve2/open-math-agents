import Mathlib

/-!
# Lifting dyadic quadratic norms with an optimal failure certificate

Source: https://mathoverflow.net/questions/466368 (Sebastian Monnet)
Credit: @asternberg

Use an integral quadratic basis 1,θ with trace T and norm P. In the
ramified case take θ a uniformizer and p=P as base uniformizer. The
break is t=min(2 v(2), 2 v(T)−1), using infinity for v(0). The two
divisibilities and the nonvanishing test in scale express just these
valuation conditions. In the unramified case T is a unit.

R is the valuation ring, K its residue field, ρ reduction. We prove the
finite algorithm in this more general ring setting. A step from precision i
to i+1 below the break, at the break and above it uses respectively one
square root, one additive quadratic equation and one linear equation in K.
Thus one pass to 2e+1 suffices. A unit up to that precision is determined
modulo squares by the usual Hensel square criterion. Failure gives both
the best possible precision and a witness already in hand.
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

theorem main :
    ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Finite K] [CharP K 2],
    ∀ (ρ : R →+* K) (p T a : R), p ≠ 0 → Function.Surjective ρ →
    (∀ x, ρ x = 0 ↔ p ∣ x) → ρ a ≠ 0 →
    (∀ t : ℕ, 0 < t → scale ρ p T t →
      (∀ (i : ℕ) (w : R × R), good p T p a i w → stepLaw ρ p T a t i w) ∧
      ∀ n : ℕ, (∃ w, good p T p a n w) ∨
        (t < n ∧ ∃ w, good p T p a t w ∧ ∀ z, ¬ good p T p a (t+1) z)) ∧
    (ρ T ≠ 0 → ∀ P : R, (∃ x, ρ x ≠ 0 ∧ good p T P a 1 (x,0)) ∧
      ∀ (i : ℕ), 0 < i → ∀ x y, ρ x ≠ 0 → good p T P a i (x,y) →
        ∃ D : K, (∀ c : R, good p T P a (i+1) (x,y+p^i*c) ↔ ρ c = D) ∧
          ∃ c : R, good p T P a (i+1) (x,y+p^i*c)) := by
  sorry

end OMA.S_mo_466368
