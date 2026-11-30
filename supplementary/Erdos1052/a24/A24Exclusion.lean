import A24TraceRoot
import A24UniformReduction

/-! Exclusion of the exponent-one factor 73 with 2-adic valuation 24. -/
namespace Erdos1052.Fifth73
open Search

theorem checkFast_closed : checkFast=true := Evidence.complete

theorem exclusion_at_24 : ExclusionAt24 :=
  exclusion_of_uniform_checked (checkFast_eq.symm.trans checkFast_closed)

#print axioms exclusion_at_24
end Erdos1052.Fifth73
