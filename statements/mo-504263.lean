import Mathlib

/-!
# Six-cuspidal pullbacks avoid every divisor in |2L|
Source: https://mathoverflow.net/questions/504263 (Francesco Polizzi)
Credit: @asternberg

For six plane points not on a conic the Hilbert function is full
from degree two onward. The ideal is 3-regular. The Hilbert–Burch
resolution has four cubics and three linear relations. We check its
degree counts, the general vanishing implication on pulling back and
the numerical Bézout obstruction when no three points are collinear.
Here A,B,C are the spaces H⁰(−L)⁴, H⁰(I(2L)), H¹(−2L)³ in the
long exact sequence. Kodaira vanishing kills the right space over ℂ.
-/
namespace OMA.S_mo_504263
def dimForms (n : ℕ) := (n+1)*(n+2)/2
theorem main :
    (dimForms 2 = 6 ∧ ∀ n : ℕ, dimForms (n+3) + 3*(n*(n+1)/2) = 6+4*dimForms n) ∧
    (∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (u : A →+ B) (v : B →+ C), u.range = v.ker →
      Subsingleton A → Subsingleton C → ∀ b, b = (0:B)) ∧
    (∀ d k : ℕ, 0 < d → k < d → 2*(2*d-2*k) < 5*(d-k)) ∧
    ∀ r : Fin 3 → ℕ, (∀ i, 4 ≤ r i) →
      (∑ i, if r i ≤ 4 then dimForms (4-r i) else 0) = 3 → ∀ i, r i = 4 := by
  sorry
end OMA.S_mo_504263
