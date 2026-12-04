import OMAStatements.S_mo_19750

open MeasureTheory Set OMA.S_mo_19750
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  intro Ω S T _ _ _ _ μ _ Y π hY
  dsimp only
  let Z : ℕ → Ω → T := fun n x => π (Y n x)
  have hprob (s n : ℕ) (w : Fin n → T) : blockProb μ Z s w = liftedProb μ Y π s w := by
    let lifts := {v : Fin n → S // ∀ i, π (v i) = w i}
    have hpartition : blockEvent Z s w = ⋃ v : lifts, blockEvent Y s v.val := by
      ext x
      change (∀ i, π (Y (s + i.val) x) = w i) ↔ x ∈ ⋃ v : lifts, blockEvent Y s v.val
      rw [Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨⟨fun i => Y (s + i.val) x, h⟩, fun _ => rfl⟩
      · rintro ⟨v, hv⟩ i
        exact (congrArg π (hv i)).trans (v.prop i)
    have hdis : Pairwise (fun v u : lifts => Disjoint (blockEvent Y s v.val)
        (blockEvent Y s u.val)) := by
      intro v u hne
      refine Set.disjoint_left.mpr fun x hv hu => hne (Subtype.ext ?_)
      funext i
      exact (hv i).symm.trans (hu i)
    have hmeas (v : Fin n → S) : MeasurableSet (blockEvent Y s v) := by
      have he : blockEvent Y s v = ⋂ i : Fin n, Y (s + i.val) ⁻¹' {v i} := by
        ext x
        simp [blockEvent]
      rw [he]
      exact MeasurableSet.iInter (fun i => hY _ (measurableSet_singleton _))
    change μ (blockEvent Z s w) = ∑' v : lifts, μ (blockEvent Y s v.val)
    rw [hpartition, measure_iUnion hdis (fun v => hmeas v.val)]
  refine ⟨hprob, ?_⟩
  change isMarkov μ Z ↔ _
  simp only [isMarkov, hprob]
