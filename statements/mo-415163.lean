import Mathlib

/-!
# A binomial form of the multiple factorial series

https://mathoverflow.net/questions/415163
Equation (1) in answer https://mathoverflow.net/a/483572 rewrites every
coefficient of the bivariate series. The coefficient of a^A b^B is a finite
sum, so the equality needs no convergence assumptions.
-/

namespace OMA.S_mo_415163

open Finset

variable {F : Type*} [Field F]

noncomputable def rising (x : F) (i : ℕ) : F := (ascPochhammer F i).eval x

noncomputable def falling (x : F) (i : ℕ) : F := (descPochhammer F i).eval x

noncomputable def generalizedChoose (x : F) (i : ℕ) : F := falling x i / i.factorial

noncomputable def summand (x y : F) (n m i r l q k : ℕ) : F :=
  (-1) ^ k *
    (((n + m + r + i - k).factorial : F) * ((k + q + l).factorial : F) /
      ((i.factorial : F) * (r.factorial : F) * (l.factorial : F) *
        (q.factorial : F) * ((n + m + r + i + q + l + 1 : ℕ) : F))) *
    (rising x i * rising y r * falling x l * falling y q /
      (rising (x + y + 1) (n + m + r + i - k) * falling (x + y - 1) (q + l + k)))

/-- The original coefficient, with j = n + i and j' = m + r determined
by the constraints n + i + l = A and m + r + q = B. -/
noncomputable def coefficient (x y : F) (A B : ℕ) : F :=
  ∑ j ∈ range (A + 1), ∑ j' ∈ range (B + 1),
    ∑ i ∈ range (j + 1), ∑ r ∈ range (j' + 1), ∑ k ∈ range (j - i + (j' - r) + 1),
      summand x y (j - i) (j' - r) i r (A - j) (B - j') k

theorem main : ∀ {F : Type*} [Field F] (x y : F) (A B : ℕ),
    coefficient x y A B =
      (↑(A + B + 1 : ℕ) : F)⁻¹ *
        ∑ j ∈ range (A + 1), ∑ j' ∈ range (B + 1),
          ((-1) ^ (j + j') * generalizedChoose x (A - j) * generalizedChoose y (B - j')) *
            ∑ i ∈ range (j + 1), ∑ r ∈ range (j' + 1),
              (generalizedChoose (x - 1 + i) i * generalizedChoose (y - 1 + r) r) *
                ∑ k ∈ Icc (i + r) (j + j'),
                  (-1) ^ k /
                    (generalizedChoose (x + y + k) k * generalizedChoose (x + y - 1) (A + B - k)) := by
  sorry

end OMA.S_mo_415163
