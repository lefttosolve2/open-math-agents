import OMAStatements.S_mo_250809

namespace OMA.X_mo_250809
open OMA.S_mo_250809

lemma mapWord {G H : Type*} [Group G] [Group H] (f : G →* H) (x : ℕ → G)
    (w : List (ℕ × Bool)) : f (evalWord x w) = evalWord (f ∘ x) w := by
  induction w with
  | nil => simp [evalWord]
  | cons p w ih =>
    rcases p with ⟨i,b⟩
    cases b <;> simp [evalWord, ih]

lemma mapVerbal {G H : Type*} [Group G] [Group H] (f : G →* H) (ws) :
    (Subgroup.closure (wordValues ws : Set G)).map f ≤ Subgroup.closure (wordValues ws) := by
  rw [MonoidHom.map_closure]
  apply Subgroup.closure_mono
  rintro _ ⟨_, ⟨w, hw, x, rfl⟩, rfl⟩
  exact ⟨w, hw, f ∘ x, (mapWord f x w).symm⟩

lemma contWord {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (w : List (ℕ × Bool)) : Continuous (fun x : ℕ → G => evalWord x w) := by
  induction w with
  | nil => exact continuous_const
  | cons p w ih =>
    rcases p with ⟨i,b⟩
    cases b
    · exact (continuous_apply i).mul ih
    · exact (continuous_apply i).inv.mul ih

lemma mapClosed {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] (f : G →* H) (hf : Continuous f) (ws) :
    ((Subgroup.closure (wordValues ws : Set G)).topologicalClosure).map f ≤
      (Subgroup.closure (wordValues ws : Set H)).topologicalClosure := by
  apply Subgroup.map_le_iff_le_comap.2
  apply Subgroup.topologicalClosure_minimal
  · exact Subgroup.map_le_iff_le_comap.1 ((mapVerbal f ws).trans (Subgroup.le_topologicalClosure _))
  · exact (Subgroup.isClosed_topologicalClosure _).preimage hf

end OMA.X_mo_250809

open ProfiniteGrp.ProfiniteCompletion OMA.S_mo_250809 OMA.X_mo_250809 in
theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro G ws
  have hEq : completedVerbal G ws = (Subgroup.closure (wordValues ws : Set (completion G))).topologicalClosure := by
    apply le_antisymm (Subgroup.topologicalClosure_mono (mapVerbal (eta G).hom ws))
    apply Subgroup.topologicalClosure_minimal
    · apply (Subgroup.closure_le _).2
      rintro _ ⟨w, hw, x, rfl⟩
      have dense : DenseRange (fun z : ℕ → G => (eta G).hom ∘ z) :=
        DenseRange.piMap (fun _ => denseRange G)
      refine dense.induction_on (p := fun z => evalWord z w ∈ completedVerbal G ws) x ?_ ?_
      · exact (Subgroup.isClosed_topologicalClosure _).preimage (contWord w)
      · intro z
        rw [← mapWord]
        apply Subgroup.le_topologicalClosure
        exact ⟨_, Subgroup.subset_closure ⟨w, hw, z, rfl⟩, rfl⟩
    · exact Subgroup.isClosed_topologicalClosure _
  refine ⟨hEq, ?_⟩
  intro e he hi
  rw [hEq]
  apply le_antisymm (mapClosed e.toMonoidHom he ws)
  intro x hx
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  apply mapClosed e.symm.toMonoidHom hi ws
  exact ⟨x, hx, rfl⟩
