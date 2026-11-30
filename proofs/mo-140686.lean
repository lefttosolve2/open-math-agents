import OMAStatements.S_mo_140686

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_140686.main := by
  classical
  intro Ω _ P _ n k X hX hInd c
  let assignments := Finset.univ.filter
    (fun a : Fin n → Fin k => ∀ j, (Finset.univ.filter fun i => a i = j).card = c j)
  let fiber (a : Fin n → Fin k) := ⋂ i, X i ⁻¹' {a i}
  have hUnion : {ω | ∀ j, (Finset.univ.filter fun i => X i ω = j).card = c j} =
      ⋃ a ∈ assignments, fiber a := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, fiber, mem_iInter, mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact ⟨fun i => X i ω, by simpa [assignments] using h, fun _ => rfl⟩
    · rintro ⟨a, ha, hω⟩
      have hEq : (fun i => X i ω) = a := funext hω
      simpa [assignments, ← hEq] using ha
  rw [hUnion, measure_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro a _
    change P (fiber a) = ∏ i, P (X i ⁻¹' {a i})
    simpa [fiber] using hInd.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun i => {a i}) (fun i _ => measurableSet_singleton _)
  · intro a _ b _ hab
    refine disjoint_left.2 fun ω ha hb => hab (funext fun i => ?_)
    have hfa := mem_iInter.1 ha i
    have hfb := mem_iInter.1 hb i
    exact (mem_singleton_iff.1 hfa).symm.trans (mem_singleton_iff.1 hfb)
  · exact fun a _ => MeasurableSet.iInter fun i => hX i (measurableSet_singleton _)
