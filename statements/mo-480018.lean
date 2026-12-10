import Mathlib

/-!
# A closed form in the family of integrals of sin^q(t) / t^r (p = 0, q = 3, r = 2)
Source: https://mathoverflow.net/questions/480018
The asker wants closed forms for I_{p,q,r} = int_0^inf ln^p(t) sin^q(t) / t^r dt. He states the case
q = r (p = 0) and says that for other q, r there are similar formulas with logarithms, without
giving them. The claim below is the first such case with q != r: for p = 0, q = 3, r = 2 the
Lebesgue integral converges absolutely and equals (3/4) ln 3.
-/

namespace OMA.S_mo_480018

theorem main :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.sin t ^ 3 / t ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.sin t ^ 3 / t ^ 2 = 3 / 4 * Real.log 3 := by
  sorry

end OMA.S_mo_480018
