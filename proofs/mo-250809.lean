import OMAStatements.S_mo_250809

open OMA.S_mo_250809 ProfiniteGrp.ProfiniteCompletion

universe u

private lemma map_evalWord {G H : Type u} [Group G] [Group H] (f : G →* H)
    (x : ℕ → G) (w : List (ℕ × Bool)) :
    f (evalWord x w) = evalWord (f ∘ x) w := by
  induction w with
  | nil => simp [evalWord]
  | cons a tail ih =>
    rcases a with ⟨i, inv⟩
    cases inv <;> simp [evalWord, ih, Function.comp_apply]

private lemma continuous_evalWord {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (w : List (ℕ × Bool)) :
    Continuous (fun y : ℕ → H => evalWord y w) := by
  induction w with
  | nil => exact continuous_const
  | cons a tail ih =>
    rcases a with ⟨i, inv⟩
    cases inv
    · exact (continuous_apply i).mul ih
    · exact (continuous_apply i).inv.mul ih

private lemma map_closure_wordValues_le {G H : Type u} [Group G] [Group H]
    (f : G →* H) (words : Set (List (ℕ × Bool))) :
    (Subgroup.closure (wordValues words : Set G)).map f ≤
      Subgroup.closure (wordValues words : Set H) := by
  rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro g ⟨w, hw, x, rfl⟩
  change f (evalWord x w) ∈ Subgroup.closure (wordValues words : Set H)
  exact Subgroup.subset_closure ⟨w, hw, f ∘ x, (map_evalWord f x w).symm⟩

private lemma map_topologicalClosure_le {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {S : Subgroup H} (f : H →* H) (hf : Continuous f)
    (hS : S.map f ≤ S) :
    S.topologicalClosure.map f ≤ S.topologicalClosure := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ closure (S : Set H) := by
    rw [← Subgroup.topologicalClosure_coe]
    exact hx
  have hsub : f '' (S : Set H) ⊆ (S : Set H) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hS ⟨y, hy, rfl⟩
  change f x ∈ (S.topologicalClosure : Set H)
  rw [Subgroup.topologicalClosure_coe]
  exact closure_mono hsub (image_closure_subset_closure_image hf ⟨x, hx', rfl⟩)

theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro G words
  have heq : completedVerbal G words =
      (Subgroup.closure (wordValues words : Set (completion G))).topologicalClosure := by
    apply le_antisymm
    · exact Subgroup.topologicalClosure_minimal _
        ((map_closure_wordValues_le (eta G).hom words).trans (Subgroup.le_topologicalClosure _))
        (Subgroup.isClosed_topologicalClosure _)
    · refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_topologicalClosure _)
      rw [Subgroup.closure_le]
      rintro _ ⟨w, hw, y, rfl⟩
      have hclosed : IsClosed ((fun z : ℕ → completion G => evalWord z w) ⁻¹'
          (completedVerbal G words : Set (completion G))) :=
        (Subgroup.isClosed_topologicalClosure _).preimage (continuous_evalWord w)
      have hsub : Set.range (Pi.map (fun _ : ℕ => etaFn G)) ⊆
          (fun z : ℕ → completion G => evalWord z w) ⁻¹'
            (completedVerbal G words : Set (completion G)) := by
        rintro _ ⟨x, rfl⟩
        change evalWord (Pi.map (fun _ : ℕ => etaFn G) x) w ∈ completedVerbal G words
        have hcomp : Pi.map (fun _ : ℕ => etaFn G) x = (eta G).hom ∘ x := funext fun _ => rfl
        rw [hcomp, ← map_evalWord (eta G).hom x w]
        exact Subgroup.le_topologicalClosure _
          ⟨evalWord x w, Subgroup.subset_closure ⟨w, hw, x, rfl⟩, rfl⟩
      have hy : y ∈ closure (Set.range (Pi.map (fun _ : ℕ => etaFn G))) :=
        DenseRange.piMap (fun _ : ℕ => denseRange G) y
      exact closure_minimal hsub hclosed hy
  refine ⟨heq, ?_⟩
  intro e he he_symm
  rw [heq]
  apply le_antisymm
  · exact map_topologicalClosure_le e.toMonoidHom he
      (map_closure_wordValues_le e.toMonoidHom words)
  · intro x hx
    have hsymm := map_topologicalClosure_le e.symm.toMonoidHom he_symm
      (map_closure_wordValues_le e.symm.toMonoidHom words)
    exact ⟨e.symm x, hsymm ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
