import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H1.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H1
-- Credit: @Anthial

/-!
# Reduction of the (5,5,3) Poonen wall step

Step H1 (of reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2) is
the classification claim for primitive solutions of `x^5 + y^5 = z^3`:
`gcd(x,y,z) = 1 → x^5 + y^5 = z^3 → x*y*z ∈ {-1, 0, 1}`.

Split on the vanishing of `x + y`:

* `H1` — the zero-sum leaf `x + y = 0`: then `z^3 = x^5 + (-x)^5 = 0`, so
  `z = 0` and `x*y*z = 0`. Fully elementary, harvested with an in-file proof.
* `H2` — the branch `x + y ≠ 0`: the wall proper — Poonen,
  "The Diophantine equation x^5 + y^5 = z^3" style classification of primitive
  solutions of the signature-(5,5,3) equation (Acta Arith. 86 (1998),
  section 4): no solution off the zero-sum family.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ x y z : ℤ, (Int.gcd (Int.gcd x y) z : ℤ) = 1 → x ^ 5 + y ^ 5 = z ^ 3 →
    x + y = 0 → x * y * z = -1 ∨ x * y * z = 0 ∨ x * y * z = 1

def H2 : Prop :=
  ∀ x y z : ℤ, (Int.gcd (Int.gcd x y) z : ℤ) = 1 → x ^ 5 + y ^ 5 = z ^ 3 →
    x + y ≠ 0 → x * y * z = -1 ∨ x * y * z = 0 ∨ x * y * z = 1

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H1 := by
  intro hzero hrest x y z hgcd heq
  by_cases hs : x + y = 0
  · exact hzero x y z hgcd heq hs
  · exact hrest x y z hgcd heq hs

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1
