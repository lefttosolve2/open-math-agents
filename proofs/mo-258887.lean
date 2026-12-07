import OMAStatements.S_mo_258887

open IntermediateField

namespace OMA.S_mo_258887

private lemma finrank_adjoin_le_prod {K : Type u} {E : Type v}
    [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (s : Finset E) :
    Module.finrank K (adjoin K (s : Set E)) ≤ generatorCost K E s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : adjoin K ((∅ : Finset E) : Set E) = ⊥ := by
      rw [Finset.coe_empty, adjoin_empty]
    rw [hbot, (IntermediateField.botEquiv (F := K) (E := E)).toLinearEquiv.finrank_eq,
      Module.finrank_self]
    simp [generatorCost]
  | @insert a t ha ih =>
    rw [generatorCost, Finset.prod_insert ha, Finset.coe_insert]
    change Module.finrank K (adjoin K (insert a (t : Set E))) ≤
      Module.finrank K (adjoin K ({a} : Set E)) * generatorCost K E t
    let L : IntermediateField K E := adjoin K (t : Set E)
    have hM : adjoin K (insert a (t : Set E)) =
        (adjoin L ({a} : Set E)).restrictScalars K := by
      apply le_antisymm
      · rw [adjoin_le_iff]
        intro x hx
        rcases hx with hxa | hx
        · rw [hxa]
          exact subset_adjoin L ({a} : Set E) (Set.mem_singleton a)
        · exact (adjoin L ({a} : Set E)).algebraMap_mem ⟨x, subset_adjoin K (t : Set E) hx⟩
      · intro x hx
        have hsub : L ≤ adjoin K (insert a (t : Set E)) :=
          adjoin_le_iff.mpr fun y hy =>
            subset_adjoin K (insert a (t : Set E)) (Set.mem_insert_of_mem a hy)
        let M' : IntermediateField L E :=
          { (adjoin K (insert a (t : Set E))) with
            algebraMap_mem' := fun y => hsub y.2 }
        have hle : adjoin L ({a} : Set E) ≤ M' := by
          rw [adjoin_le_iff]
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact subset_adjoin K (insert a (t : Set E)) (Set.mem_insert a (t : Set E))
        exact hle hx
    rw [hM]
    have hmul : Module.finrank K L * Module.finrank L (adjoin L ({a} : Set E)) =
        Module.finrank K ((adjoin L ({a} : Set E)).restrictScalars K) :=
      Module.finrank_mul_finrank K L (adjoin L ({a} : Set E))
    rw [← hmul]
    have hintK : IsIntegral K a := Algebra.IsIntegral.isIntegral a
    have hintL : IsIntegral L a := Algebra.IsIntegral.isIntegral a
    have hdegL : Module.finrank L (adjoin L ({a} : Set E)) = (minpoly L a).natDegree :=
      adjoin.finrank hintL
    have hdegK : Module.finrank K (adjoin K ({a} : Set E)) = (minpoly K a).natDegree :=
      adjoin.finrank hintK
    have hdvd : minpoly L a ∣ (minpoly K a).map (algebraMap K L) := by
      apply minpoly.dvd
      rw [Polynomial.aeval_map_algebraMap, minpoly.aeval]
    have hne : (minpoly K a).map (algebraMap K L) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hintK)
    have hle_deg : Module.finrank L (adjoin L ({a} : Set E)) ≤
        Module.finrank K (adjoin K ({a} : Set E)) := by
      rw [hdegL, hdegK]
      calc (minpoly L a).natDegree
          ≤ ((minpoly K a).map (algebraMap K L)).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hne
        _ = (minpoly K a).natDegree := Polynomial.natDegree_map _
    calc Module.finrank K L * Module.finrank L (adjoin L ({a} : Set E))
        ≤ generatorCost K E t * Module.finrank K (adjoin K ({a} : Set E)) :=
          Nat.mul_le_mul ih hle_deg
      _ = Module.finrank K (adjoin K ({a} : Set E)) * generatorCost K E t := Nat.mul_comm _ _

end OMA.S_mo_258887

theorem OMA.solution : type_of% @OMA.S_mo_258887.main := by
  intro K E _ _ _ _ _
  have htop_eq : Module.finrank K (⊤ : IntermediateField K E) = Module.finrank K E :=
    (IntermediateField.topEquiv (F := K) (E := E)).toLinearEquiv.finrank_eq
  let S : Set ℕ :=
    {d : ℕ | ∃ s : Finset E,
      IntermediateField.adjoin K (s : Set E) = ⊤ ∧ d = OMA.S_mo_258887.generatorCost K E s}
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  have hmem : Module.finrank K E ∈ S := by
    refine ⟨{α}, ?_, ?_⟩
    · simpa using hα
    · simp only [OMA.S_mo_258887.generatorCost, Finset.prod_singleton]
      have htop : IntermediateField.adjoin K ({α} : Set E) = ⊤ := hα
      rw [htop, htop_eq]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · exact le_csInf ⟨Module.finrank K E, hmem⟩ (by
      rintro d ⟨s, hs, rfl⟩
      have h := OMA.S_mo_258887.finrank_adjoin_le_prod (K := K) (E := E) s
      rw [hs, htop_eq] at h
      exact h)
