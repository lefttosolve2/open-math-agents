import Mathlib

/-!
# Generator degrees for a quadratic twist over the rational function field

T. Combot asks about the group of solutions of A Y² = 4 X³ + a X + b.
The nonsingular cubic is understood to include its point at infinity. The
question and its comments distinguish finite generation for a nonsquare
A from the constant curve. Degree means the larger of the degrees of a
reduced numerator and denominator, as in Combot's comment of August 6.

Source: https://mathoverflow.net/questions/307478
Credit: @manolosake
-/

namespace OMA.S_mo_307478

open Polynomial
noncomputable section
open scoped Classical

abbrev K := RatFunc ℂ

def radicand (A : ℂ[X]) : K := algebraMap ℂ[X] K A

def curve (A : ℂ[X]) (a b : ℂ) : WeierstrassCurve K :=
  ⟨0, 0, 0, RatFunc.C a * radicand A ^ 2 / 4,
    RatFunc.C b * radicand A ^ 3 / 4⟩

def toWeierstrass (A : ℂ[X]) (P : K × K) : K × K :=
  (radicand A * P.1, radicand A ^ 2 * P.2 / 2)

def twistEquation (A : ℂ[X]) (a b : ℂ) (x y : K) : Prop :=
  radicand A * y ^ 2 = 4 * x ^ 3 + RatFunc.C a * x + RatFunc.C b

/-- The invertible affine change identifies the original equation with the
Weierstrass equation. The point at infinity on the latter supplies zero. -/
def groupModel (A : ℂ[X]) (a b : ℂ) : Prop :=
  (curve A a b).IsElliptic ∧ Function.Bijective (toWeierstrass A) ∧
    ∀ x y : K, twistEquation A a b x y ↔
      (curve A a b).toAffine.Equation (toWeierstrass A (x,y)).1 (toWeierstrass A (x,y)).2

def rationalDegree (f : K) : ℕ := max f.num.natDegree f.denom.natDegree

/-- Degrees are measured in the original coordinates (X,Y). -/
def pointDegree (A : ℂ[X]) (a b : ℂ) : (curve A a b).toAffine.Point → ℕ
  | .zero => 0
  | .some u v _ => max (rationalDegree (u / radicand A))
      (rationalDegree (2 * v / radicand A ^ 2))

def hasBoundedGenerators (A : ℂ[X]) (a b : ℂ) (B : ℕ) : Prop :=
  ∃ S : Finset (curve A a b).toAffine.Point,
    AddSubgroup.closure (S : Set (curve A a b).toAffine.Point) = ⊤ ∧
      ∀ P ∈ S, pointDegree A a b P ≤ B

/-- Nonconstant nonsquare twists have finite generating sets. The final
question asks whether a single choice of bound depending only on deg A
works for all of them. The proposed answer is negative. -/
theorem main :
    (∀ (A : ℂ[X]) (a b : ℂ), A ≠ 0 → a ^ 3 + 27 * b ^ 2 ≠ 0 → groupModel A a b) ∧
    (∀ (A : ℂ[X]) (a b : ℂ), ¬ IsSquare A → a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∃ B, hasBoundedGenerators A a b B) ∧
    ¬ ∃ bound : ℕ → ℕ, ∀ (A : ℂ[X]) (a b : ℂ), ¬ IsSquare A → a ^ 3 + 27 * b ^ 2 ≠ 0 →
      hasBoundedGenerators A a b (bound A.natDegree) := by
  sorry

end
end OMA.S_mo_307478
