import InfoTheory.Solutions.HypercontractivityRibbonDiscreteOneCoordinate

namespace InfoTheory.Solutions.HypercontractivityRibbonDiscrete

open InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.HypercontractivityRibbonDiscreteSupport

/-- The catalogue implication follows by testing one fixed exceptional symbol. -/
theorem proof : Statement := by
  intro m hm α h0 h1 p q hp hpq h2 P htest
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  change passesTwoValuedHCTest (qscJoint h2 h0 h1) p q at htest
  let i : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨1, by omega⟩
  apply (ribbon_iff_oneCoordinate hm h0 h1 i hp hpq).mpr
  intro f hf hs
  apply (twoValuedTest_iff h2 h0 h1 p q (hp.trans_le hpq)).mp htest f hf
  refine ⟨f i, f k, fun j => ?_⟩
  by_cases hj : j = i
  · exact Or.inl (congrArg f hj)
  · exact Or.inr (hs j hj k (by intro he; have := congrArg Fin.val he; simp [i, k] at this))

end InfoTheory.Solutions.HypercontractivityRibbonDiscrete
