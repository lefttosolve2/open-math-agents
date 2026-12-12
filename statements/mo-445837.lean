import Mathlib

/-!
# Extending Washington's construction beyond cyclic cubics

Source: https://mathoverflow.net/questions/445837 (Stanley Yao Xiao)
Credit: @asternberg

Test the printed quartic literally, and distinguish it from the usual
anti-resolvent obtained by summing three compatible square roots.
Use f(X)=X³−3X+9, d=0 and e=±3. The irreducible cubic has nonsquare
discriminant. The two opposite points agree modulo doubling in any
abelian group. A real embedding separates the two quartic fields.

For the anti-resolvent, the four even sign choices and the discriminant
identity need no Galois hypothesis. Even here, ramification obstructs the
proposed field-discriminant rule. The same example has an Eisenstein
quartic at 3, whereas the cubic has a simple root after x=3u and
division by 9. The last two clauses record these local tests.
-/

namespace OMA.S_mo_445837
open Polynomial
noncomputable section

def cubic : ℤ[X] := X^3 - C 3 * X + C 9
def quart (a b : ℤ) : ℤ[X] := X^4 + C a * X^2 + C b * X + C 12
def poly (a b : ℤ) := (quart a b).map (Int.castRingHom ℚ)

def anti (b c e x : ℂ) := x^4 - 2*b*x^2 - 8*e*x + b^2 - 4*c

def fourDisc (x y z w : ℂ) :=
  ((x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w))^2

theorem main :
    Irreducible (cubic.map (Int.castRingHom ℚ)) ∧
    (-4*(-3:ℤ)^3-27*9^2 < 0) ∧
    (∀ (G : Type) [AddCommGroup G] (P : G), P - (-P) = (2:ℕ) • P) ∧
    Irreducible (poly (-24) 0) ∧ Irreducible (poly 24 0) ∧
    IsEmpty (AdjoinRoot (poly 24 0) ≃ₐ[ℚ] AdjoinRoot (poly (-24) 0)) ∧
    (∀ x r s t : ℂ,
      anti (r^2+s^2+t^2) (r^2*s^2+s^2*t^2+t^2*r^2) (r*s*t) x =
        (x-(r+s+t))*(x-(r-s-t))*(x-(-r+s-t))*(x-(-r-s+t)) ∧
      fourDisc (r+s+t) (r-s-t) (-r+s-t) (-r-s+t) =
        4096 * ((r^2-s^2)*(r^2-t^2)*(s^2-t^2))^2) ∧
    (Irreducible (poly 0 (-24)) ∧
      (∀ i < 4, (3:ℤ) ∣ (quart 0 (-24)).coeff i) ∧
      ¬ (9:ℤ) ∣ (quart 0 (-24)).coeff 0) ∧
    (∀ u : ℤ, cubic.eval (3*u) = 9*(3*u^3-u+1)) ∧
    (3:ℤ) ∣ (3*1^3-1+1) ∧ ¬ (3:ℤ) ∣ (9*1^2-1) := by
  sorry

end
end OMA.S_mo_445837
