import Mathlib

/-!
# Large rank towers with a prescribed elliptic fibre

Source: https://mathoverflow.net/questions/448206 (Dimitri Koshelev)
Credit: @asternberg

Use Ulmer's odd conductor degree theorem and the product of curves
criterion for BSD (Park City lectures, IV.3.1.1 and III.9.1). In
characteristic >3 it suffices to have an odd number of multiplicative
fibres away from zero and infinity, good reduction at zero, and domination
by a product of curves after the power base changes. Here infinity is
additive, with integral j. We give these certificates explicitly.

The pencil is y² = x³+(a+t)x+b−ct. Its fibre at zero is the prescribed
curve itself. The reduced discriminant D below omits only the invertible
factor −16. We check degree three and simple roots away from zero, with
nonvanishing c₄ there. Thus j has a pole. For t=s^d the covering curves
use coordinates (x,w,u) and (v,h), respectively. We check the map and
surjectivity above the dense open x≠c, x³+ax+b≠0 over every algebraically
closed extension. The final inequality makes Ulmer's lower bound
(p^m+1)/(2m)−C unbounded over the original constant field.
-/

namespace OMA.S_mo_448206

open Polynomial
noncomputable section

variable {K : Type} [Field K]

def disc (a b : K) := 4*a^3 + 27*b^2
def jf (a b : K) := 1728 * (4*a^3) / disc a b
def fibre (a b x : K) := x^3 + a*x + b
def D (a b c : K) : K[X] :=
  Polynomial.C 4*(Polynomial.C a+X)^3 + Polynomial.C 27*(Polynomial.C b-Polynomial.C c*X)^2

def dominates (a b c : K) (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (ι : K →+* L),
    let F := fibre (ι a) (ι b)
    let g := fun x => x - ι c
    (∀ x w u v h : L, w^2=F x → u^d*g x=F x → h^2=1+v^d →
      (w*h)^2=F x+(u*v)^d*g x) ∧
    (∀ x y s : L, F x ≠ 0 → g x ≠ 0 → y^2=F x+s^d*g x →
      ∃ w u v h : L, w^2=F x ∧ u^d*g x=F x ∧ h^2=1+v^d ∧
        w*h=y ∧ u*v=s)

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)], 3 < p →
    (∀ j : ZMod p, ∃ a b : ZMod p, disc a b ≠ 0 ∧ jf a b = j) ∧
    (∀ a b : ZMod p, disc a b ≠ 0 → ∃ c : ZMod p,
      fibre a b c ≠ 0 ∧ b + a*c ≠ 0 ∧
      (D a b c).eval 0 = disc a b ∧ (D a b c).natDegree = 3 ∧
      (D a b c).discr ≠ 0 ∧ (D a b c).eval (-a) ≠ 0 ∧
      ∀ d : ℕ, 0 < d → dominates a b c d) ∧
    ∀ B C : ℕ, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ p^m+1 ∧ 2*m*(B+C) ≤ p^m+1 := by
  sorry

end
end OMA.S_mo_448206
