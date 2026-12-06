import OMAStatements.S_mo_445082

-- Reduction mo-445082.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_445082_R1

open OMA.S_mo_445082

def H1 : Prop := (∀ (f : I × I → I) (hf : Measurable f) (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      CondIndepFun (MeasurableSpace.comap f inferInstance) hf.comap_le
        (Prod.fst : I × I → I) Prod.snd (μ.prod ν) ↔ cellTest μ ν f)

def H2 : Prop := (∀ (f : I × I → I) (hf : Measurable f), preserves f hf → rectangular f)

def H3 : Prop := (∀ (f : I × I → I) (hf : Measurable f), (range f).Countable → (rectangular f ↔ preserves f hf))

def H4 : Prop := (∃ (f : I × I → I) (hf : Measurable f), rectangular f ∧
      ¬CondIndepFun (MeasurableSpace.comap f inferInstance) hf.comap_le
        (Prod.fst : I × I → I) Prod.snd ((volume : Measure I).prod volume))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_445082.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_445082_R1
