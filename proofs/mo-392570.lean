import OMAStatements.S_mo_392570
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392570.main) := by
  intro h
  have key := @h (ULift Bool) (ULift Bool) ⊤ ⊤ (fun x => ULift.up x.down)
    (by rw [continuous_iff_coinduced_le]; exact le_top)
  have key2 := key.2 (by
    intro u v hu _ huv
    refine ⟨u ∘ (fun x => ULift.up x.down), ?_, rfl, ?_⟩
    · exact @Continuous.comp _ _ _ ⊤ ⊤ (OMA.S_mo_392570.upTopology OMA.S_mo_392570.leftRel) _ _ hu (by rw [continuous_iff_coinduced_le]; exact le_top)
    · funext y
      exact congrFun huv (ULift.up y.down))
  have h2 := key2.2.2
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := @t2_separation _ ⊤ h2 (ULift.up true) (ULift.up false) (by simp)
  have hU' : U = Set.univ := by
    rcases (TopologicalSpace.isOpen_top_iff U).1 hU with h | h
    · simp [h] at hxU
    · exact h
  have hV' : V = Set.univ := by
    rcases (TopologicalSpace.isOpen_top_iff V).1 hV with h | h
    · simp [h] at hyV
    · exact h
  subst hU' hV'
  simp at hd

