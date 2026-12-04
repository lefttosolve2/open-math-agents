import OMAStatements.S_mo_140686
import Mathlib

/-!
The event that the counts equal c is the disjoint union, over the admissible assignments a,
of the events that X i = a i for every i. Each such event has probability the product of the
P (X i = a i), by independence.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_140686.main := by
  intro Ω _ P _ n k X hX hInd c
  have hset : ∀ a : Fin n → Fin k,
      {ω | ∀ i, X i ω = a i} = ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' {a i} := by
    intro a
    ext ω
    simp
  have hE : {ω | ∀ j, (Finset.univ.filter fun i => X i ω = j).card = c j} =
      ⋃ a ∈ Finset.univ.filter
        (fun a : Fin n → Fin k => ∀ j, (Finset.univ.filter fun i => a i = j).card = c j),
        {ω | ∀ i, X i ω = a i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      exact ⟨fun i => X i ω, h, fun _ => rfl⟩
    · rintro ⟨a, ha, hω⟩ j
      simp only [hω]
      exact ha j
  rw [hE, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [hset a, hInd.measure_inter_preimage_eq_mul Finset.univ (sets := fun i => {a i})
      (fun _ _ => measurableSet_singleton _)]
    rfl
  · intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hab (funext fun i => (h1 i).symm.trans (h2 i))
  · intro a _
    rw [hset a]
    exact Finset.measurableSet_biInter _ fun i _ => hX i (measurableSet_singleton _)
