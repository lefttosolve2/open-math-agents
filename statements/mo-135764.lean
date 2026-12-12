import Mathlib

/-!
# Local exactness of the holomorphic logarithmic de Rham complex

Source: https://mathoverflow.net/questions/135764
Credit: @treybeathard-jpg

The question works in holomorphic coordinates centered at a point of a smooth
divisor, with the divisor given by $x_0=0$. We use the convergent Taylor series
model for these holomorphic germs in all positive dimensions. The logarithmic
basis is $dx_0/x_0,dx_1,\ldots,dx_n$.

For coefficient indexing, write each ordinary differential $dx_i$ as
$x_i\,d\log x_i$. An index set S denotes the wedge of the $d\log x_i$ in
increasing order. The exponent vector then includes one power of $x_i$ for
each ordinary differential in S. The support condition enforces these factors
and allows logarithmic poles only along $x_0=0$.
-/

namespace OMA.S_mo_135764

abbrev MultiIndex (n : ℕ) := Fin (n + 1) → ℕ

abbrev FormCoeffs (n : ℕ) := MultiIndex n → Finset (Fin (n + 1)) → ℂ

/-- An analytic logarithmic form in these coordinates and in degree `k`.
Absolute summability at a common positive radius gives convergent coefficients
on a polydisc. -/
def IsLogForm {n : ℕ} (k : ℕ) (f : FormCoeffs n) : Prop :=
  (∀ w S, f w S ≠ 0 → S.card = k ∧ ∀ i ∈ S, i = 0 ∨ 0 < w i) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ S, Summable (fun w => ‖f w S‖ * r ^ (∑ i, w i))

/-- The sign for inserting the differential indexed by `i` into the increasing wedge. -/
noncomputable def wedgeSign {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℂ :=
  (-1 : ℂ) ^ (S.filter (fun j => j < i)).card

/-- The exterior derivative on the logarithmic coefficients. On each
monomial of exponent `w` the differential is exterior multiplication by
the one-form with coefficients `w i`. -/
noncomputable def exteriorD {n : ℕ} (f : FormCoeffs n) : FormCoeffs n :=
  fun w S => ∑ i ∈ S, wedgeSign S i * (w i : ℂ) * f w (S.erase i)

theorem main :
    ∀ (n k : ℕ), 2 ≤ k → ∀ f : FormCoeffs n, IsLogForm k f →
      (exteriorD f = 0 ↔ ∃ g : FormCoeffs n, IsLogForm (k - 1) g ∧ exteriorD g = f) := by
  sorry

end OMA.S_mo_135764
