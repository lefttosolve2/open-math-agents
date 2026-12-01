import OMAStatements.S_mo_19750
import Mathlib

open OMA.S_mo_19750

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  intro Ω S T _ _ _ _ μ _ Y π hY
  have part1 : ∀ (s n : ℕ) (w : Fin n → T),
      blockProb μ (fun n x => π (Y n x)) s w = liftedProb μ Y π s w := by
    intro s n w
    unfold blockProb liftedProb
    have hU : blockEvent (fun n x => π (Y n x)) s w =
        ⋃ v : {v : Fin n → S // ∀ i, π (v i) = w i}, blockEvent Y s v.val := by
      ext x
      simp only [blockEvent, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨⟨fun i => Y (s + i.val) x, h⟩, fun i => rfl⟩
      · rintro ⟨⟨v, hv⟩, hx⟩ i
        rw [hx i]; exact hv i
    rw [hU]
    refine measure_iUnion ?_ ?_
    · intro v v' hne
      refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
      apply Subtype.ext
      funext i
      simp only [blockEvent, Set.mem_setOf_eq] at hx hx'
      rw [← hx i, ← hx' i]
    · intro v
      have : blockEvent Y s v.val = ⋂ i, Y (s + i.val) ⁻¹' {v.val i} := by
        ext x; simp [blockEvent]
      rw [this]
      exact MeasurableSet.iInter fun i => hY _ (measurableSet_singleton _)
  refine ⟨part1, ?_⟩
  simp only [isMarkov, part1]
