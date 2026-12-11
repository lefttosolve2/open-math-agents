import Mathlib

/-! # Question regarding intersection product in Chow group of P^n × P^m
https://mathoverflow.net/questions/336573

We use the integral Chow ring presentation Z[h,k]/(h^(n+1),k^(m+1)),
with h the base and k the fiber hyperplane. A bundle with trivial
projectivization is a line twist O(d) of the trivial rank m+1 bundle
(the transition functions of a lift of the trivial projective frames
are scalars). In the lines convention the tautological subline is
O(d,-1). Whitney's formula gives c(Q)=(1+d*h)^(m+1)/(1+d*h-k).
The pulled-back line and the horizontal line are Poincaré dual to
h^(n-1) and h^(n-1)*k^m respectively. -/
namespace OMA.S_mo_336573
open Polynomial
noncomputable section
abbrev R := Polynomial (Polynomial ℤ)
def h : R := C X
def k : R := X

/-- Homogeneous degree m in the total Chern class computed by the tautological sequence. -/
def topQuotient (m : ℕ) (d : ℤ) : R :=
  ∑ i ∈ Finset.range (m+1), ((m+1).choose i : R) * ((d : R)*h)^i * (k-(d : R)*h)^(m-i)

/-- The proposed intersection identity, as a congruence in the Chow presentation. -/
theorem main : ∀ n m : ℕ, 0 < n → 0 < m → ∀ d : ℤ,
    ∃ a b : R, h^(n-1)*topQuotient m d - h^(n-1)*k^m = h^(n+1)*a + k^(m+1)*b := by sorry
end
end OMA.S_mo_336573
