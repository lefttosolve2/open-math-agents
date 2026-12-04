import OMAStatements.S_mo_140686

namespace ZetaAux140686

open MeasureTheory ProbabilityTheory

theorem sol : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n k : ℕ) (X : Fin n → Ω → Fin k)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P) (c : Fin k → ℕ),
    P {ω | ∀ j, (Finset.univ.filter fun i => X i ω = j).card = c j} =
      ∑ a ∈ Finset.univ.filter
        (fun a : Fin n → Fin k => ∀ j, (Finset.univ.filter fun i => a i = j).card = c j),
        ∏ i, P {ω | X i ω = a i} := by
  intro Ω _ P _ n k X hX hInd c
  have hE : {ω | ∀ j, (Finset.univ.filter fun i => X i ω = j).card = c j} =
      ⋃ a ∈ (Finset.univ.filter
        (fun a : Fin n → Fin k => ∀ j, (Finset.univ.filter fun i => a i = j).card = c j)),
        {ω | ∀ i, X i ω = a i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      exact ⟨fun i => X i ω, h, fun i => rfl⟩
    · rintro ⟨a, ha, hω⟩
      have : (fun i => X i ω) = a := funext hω
      subst this
      exact ha
  rw [hE, measure_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro a _
    have := hInd.measure_inter_preimage_eq_mul Finset.univ (sets := fun i => ({a i} : Set (Fin k)))
      (fun i _ => measurableSet_singleton _)
    have e : (⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' ({a i} : Set (Fin k))) =
        {ω | ∀ i, X i ω = a i} := by
      ext ω; simp
    rw [← e]
    exact this
  · intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb
    apply hab
    funext i
    rw [← ha i, ← hb i]
  · intro a _
    have : {ω | ∀ i, X i ω = a i} = ⋂ i, X i ⁻¹' ({a i} : Set (Fin k)) := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun i => hX i (measurableSet_singleton _)

end ZetaAux140686

theorem OMA.solution : type_of% @OMA.S_mo_140686.main := ZetaAux140686.sol
