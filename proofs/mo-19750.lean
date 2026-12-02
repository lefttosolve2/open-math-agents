import OMAStatements.S_mo_19750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  intro Ω S T _ _ _ _ μ _ Y π hY
  have h1 : ∀ (s n : ℕ) (w : Fin n → T),
      OMA.S_mo_19750.blockProb μ (fun n x => π (Y n x)) s w =
        OMA.S_mo_19750.liftedProb μ Y π s w := by
    intro s n w
    unfold OMA.S_mo_19750.blockProb OMA.S_mo_19750.liftedProb
    have hset : OMA.S_mo_19750.blockEvent (fun n x => π (Y n x)) s w =
        ⋃ v : {v : Fin n → S // ∀ i, π (v i) = w i},
          OMA.S_mo_19750.blockEvent Y s v.val := by
      ext x
      simp only [OMA.S_mo_19750.blockEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨⟨fun i => Y (s + i.val) x, h⟩, fun i => rfl⟩
      · rintro ⟨v, hv⟩ i
        rw [hv i]
        exact v.2 i
    rw [hset]
    apply MeasureTheory.measure_iUnion
    · intro v v' hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      apply hne
      apply Subtype.ext
      funext i
      simp only [OMA.S_mo_19750.blockEvent, Set.mem_ofPred_eq] at hx hx'
      rw [← hx i, hx' i]
    · intro v
      have : OMA.S_mo_19750.blockEvent Y s v.val =
          ⋂ i : Fin n, (Y (s + i.val)) ⁻¹' {v.val i} := by
        ext x
        simp [OMA.S_mo_19750.blockEvent]
      rw [this]
      exact MeasurableSet.iInter fun i => hY _ (MeasurableSet.singleton _)
  refine ⟨h1, ?_⟩
  unfold OMA.S_mo_19750.isMarkov
  simp only [h1]
