import Mathlib

/-!
# Short certificates from an off-line zero, without any separation hypothesis

Source: https://mathoverflow.net/questions/498281 (Geoffrey Irving)
Credit: @asternberg

Proof length depends on the verifier. We give an explicit certificate
system with a fixed arithmetic verifier, with separate bounds for input
size and arithmetic work. There is no assertion that it is optimal.

The input consists of natural numbers h, d and signed integers a, b.
Write T = 2^(h+8), P = T^(100(d+1)). Here 2^h bounds absolute height
and 1/d is a lower bound on the distance to the critical line. Each of
a,b has magnitude at most T P^4, hence uses at most
2 + (h+8)(1+400(d+1)) bits including sign. The certificate has length
O((h+8)(d+1)) bits. Upper bounds may be rounded up to powers of two.

The verifier below involves only rational arithmetic. Complex values are
Gaussian rationals, and normSq is the sum of two squares. Each product
for an approximate inverse power is a prefix of the next. Sharing those
prefixes uses P^24 factors and P^4 additions of sampled terms. This is
an arithmetic operation estimate. No unit-cost bit complexity assumption
or zeta evaluation oracle is needed for the soundness assertion.

A sufficiently small value of the finite expression is itself a
certificate. In particular a verifier needs no count of enclosed zeros,
multiplicity data, or hypothesized lower bound on distances between
neighboring zeros. The theorem gives both soundness and a size guarantee
from any zero in the open critical strip off the critical line. It neither
asserts nor presupposes that there is such a zero.
-/

namespace OMA.S_mo_498281

def cap (h : ℕ) := 2^(h+8)
def scale (h d : ℕ) := cap h ^ (100*(d+1))

noncomputable section

def sample (P : ℕ) (a b : ℤ) : ℂ :=
  (a : ℂ) / (P:ℂ)^4 + ((b:ℂ) / (P:ℂ)^4) * Complex.I

/-- Euler stepping from 1 to n on the mesh 1/D. -/
def approx (D n : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range ((n-1)*D), (1 - s / ((D:ℂ) + j))

def checkValue (P : ℕ) (s : ℂ) : ℂ :=
  let K := P^4
  let D := P^20
  (s-1) * (∑ j ∈ Finset.range (K+1), approx D (j+1) s) +
    ((K:ℂ)+1) * approx D (K+1) s

def accepts (h d : ℕ) (a b : ℤ) : Prop :=
  let P := scale h d
  let z := sample P a b
  1 ≤ d ∧ a.natAbs ≤ cap h * P^4 ∧ b.natAbs ≤ cap h * P^4 ∧
  1/2 + 1/(2*(d:ℝ)) ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ (cap h : ℝ)/2 ∧
    Complex.normSq (checkValue P z) * (P:ℝ)^2 ≤ 1

theorem main :
    (∀ (h d : ℕ) (a b : ℤ), accepts h d a b → ¬ RiemannHypothesis) ∧
    ∀ h d : ℕ, 1 ≤ d → ∀ ρ : ℂ, riemannZeta ρ = 0 →
      0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ (2:ℝ)^h →
      1/(d:ℝ) ≤ |ρ.re - 1/2| → ∃ a b : ℤ, accepts h d a b := by
  sorry

end
end OMA.S_mo_498281
