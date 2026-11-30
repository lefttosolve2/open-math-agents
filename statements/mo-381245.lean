import Mathlib

/-!
# A bad-reduction counterexample for the genus-one quartic question

Source: https://mathoverflow.net/questions/381245
Credit: @romechenko

For every odd prime, take a unit `a` with nonsquare residue and the
quartic `a X⁴ + p²`. It is separable, and `(0,p)` is an integral
point on the associated genus-one curve. At any point with integral
`x`, the equation also forces `y` to be integral. Reduction then
forces `x = 0` in the residue field. Thus the distinct-reduction
condition in the question fails before imposing any condition in
the Jacobian.
-/

namespace OMA.S_mo_381245

open Polynomial

noncomputable def quartic (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) : ℤ_[p][X] :=
  C a * X ^ 4 + C ((p : ℤ_[p]) ^ 2)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∃ a : ℤ_[p], ¬ IsSquare (PadicInt.toZMod a) ∧
        let f := quartic p a
        let fq := f.map (algebraMap ℤ_[p] ℚ_[p])
        f.natDegree = 4 ∧ fq.Separable ∧
          fq.eval 0 = (p : ℚ_[p]) ^ 2 ∧
          ∀ (x : ℤ_[p]) (y : ℚ_[p]),
            fq.eval (algebraMap ℤ_[p] ℚ_[p] x) = y ^ 2 → PadicInt.toZMod x = 0 := by
  sorry

end OMA.S_mo_381245
