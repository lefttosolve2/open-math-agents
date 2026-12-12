import Mathlib

/-!
# Finite base intersection on a Kummer quartic

Source: https://mathoverflow.net/questions/506841 (Arn)
Credit: @asternberg

On the minimal K3 resolution, the restriction lifts to an automorphism.
In a local trivialization let P be the four original forms, Q the
four base-point-free pullbacks under that automorphism. The first
test gives a single fixed divisor, so isolated base points downstairs
can only be nodes.

For finite base intersection write the moving class as
N = dH − ∑ mᵢ Eᵢ, where d is the ambient degree, H²=4 and Eᵢ²=−2.
Then N²=4. With at most two nodes put N=dH−mE−nF. The classes
tested below are

  Hⱼ = (1+2j²)H − 2j(j+1)E − 2j(j−1)F,
  Eⱼ = j(j−1)H + (1−j²)E + (2j−j²)F,
  Fⱼ = j(j+1)H − (j²+2j)E + (1−j²)F.

They have squares 4,−2,−2 and are effective by Riemann–Roch.
The three coordinates of the test are N.Hⱼ/4, N.Eⱼ/2, N.Fⱼ/2.
Nefness forces d=2k²+1 with both multiplicities specified. With
just one node this forces the cubic projection involution up to
a projectivity. The last identities check that transformation on
A(x)t²+B(x)t+C(x)=0, where A,B,C have degrees 2,3,4.
-/

namespace OMA.S_mo_506841

def D (d m n j : ℤ) := (1+2*j^2)*d - j*(j+1)*m - j*(j-1)*n
def M (d m n j : ℤ) := 2*j*(j-1)*d + (1-j^2)*m + (2*j-j^2)*n
def N (d m n j : ℤ) := 2*j*(j+1)*d - (j^2+2*j)*m + (1-j^2)*n
def bounds (d m n : ℤ) : Prop :=
  2*d^2-m^2-n^2 = 2 ∧
    ∀ j, 0 ≤ D d m n j ∧ 0 ≤ M d m n j ∧ 0 ≤ N d m n j

theorem main :
    (∀ (R : Type) [CommRing R] (P Q b : Fin 4 → R),
      (∑ j, b j * Q j) = 1 → (∀ i j, P i*Q j=P j*Q i) →
      ∃! a : R, (∀ i, P i = a*Q i) ∧
        ∀ z : R, (∀ i, z ∣ P i) ↔ z ∣ a) ∧
    (∀ j : ℤ,
      4*(1+2*j^2)^2 - 2*(2*j*(j+1))^2 - 2*(2*j*(j-1))^2 = 4 ∧
      4*(j*(j-1))^2 - 2*(1-j^2)^2 - 2*(2*j-j^2)^2 = -2 ∧
      4*(j*(j+1))^2 - 2*(j^2+2*j)^2 - 2*(1-j^2)^2 = -2 ∧
      0 ≤ j*(j-1) ∧ 0 ≤ j*(j+1)) ∧
    (∀ d m n : ℤ, bounds d m n ↔
      ∃ k : ℤ, d = 2*k^2+1 ∧ m = 2*k*(k+1) ∧ n = 2*k*(k-1)) ∧
    (∀ d m : ℤ, 0 < m → bounds d m 0 → d = 3 ∧ m = 4) ∧
    (∀ d m n : ℤ, 0 < m → 0 < n → bounds d m n → 9 ≤ d) ∧
    ∀ (A B C t x : ℂ), let s := -A*t-B
      A^3*s^2 + A^3*B*s + A^4*C = A^4*(A*t^2+B*t+C) ∧
      A^3*(A*x) = A^4*x ∧ -A^3*s-A^3*B = A^4*t ∧
      (A+B+C=0 → -A-B=C ∧ A*x = -(B+C)*x) := by
  sorry

end OMA.S_mo_506841
