import OMAStatements.S_opg_what_outer_reloids_are_equal_to_inner_ones

-- Problem: Which outer reloids are equal to inner ones
-- Upstream: formal-conjectures statements/opg-what-outer-reloids-are-equal-to-inner-ones.lean:0 (declaration OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones Filter Set

theorem OMA.solution : type_of% @OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones.main := by
  classical
  intro A B f
  have ml : ∀ {X X' Y}, f.contact X Y → X ⊆ X' → f.contact X' Y := fun h s => by
    rw [← union_eq_right.mpr s, f.union_left]; exact .inl h
  have mr : ∀ {X Y Y'}, f.contact X Y → Y ⊆ Y' → f.contact X Y' := fun h s => by
    rw [← union_eq_right.mpr s, f.union_right]; exact .inl h
  have ext : ∀ {X Y}, f.contact X Y → ∃ u v, X ∈ u ∧ Y ∈ v ∧ Linked f u v := fun {X Y} hXY => by
    let F : Filter A :=
      ⟨{S | ¬ f.contact Sᶜ Y}, by simp [f.empty_left],
       fun h s c => h (ml c (compl_subset_compl.mpr s)),
       fun h₁ h₂ c => by rw [compl_inter, f.union_left] at c; exact c.elim h₁ h₂⟩
    have : (F ⊓ principal X).NeBot := inf_principal_neBot_iff.mpr fun S hS => by
      by_contra h; exact hS (ml hXY fun a ha ha' => h ⟨a, ha', ha⟩)
    let u := Ultrafilter.of (F ⊓ principal X)
    have hu := Ultrafilter.of_le (F ⊓ principal X)
    have hcu : ∀ X' ∈ (u : Filter A), f.contact X' Y := fun X' hX' => by
      by_contra h
      exact (Ultrafilter.compl_mem_iff_notMem.mp <| hu <| mem_inf_of_left <| show ¬ f.contact X'ᶜᶜ Y by simpa using h) hX'
    let G : Filter B :=
      ⟨{T | ∃ X' ∈ (u : Filter A), ¬ f.contact X' Tᶜ}, ⟨univ, univ_mem, by simp [f.empty_right]⟩,
       fun ⟨X', hX', c⟩ s => ⟨X', hX', fun h' => c (mr h' (compl_subset_compl.mpr s))⟩,
       fun ⟨X₁, h₁, c₁⟩ ⟨X₂, h₂, c₂⟩ => ⟨X₁ ∩ X₂, inter_mem h₁ h₂, fun h => by
         rw [compl_inter, f.union_right] at h
         exact h.elim (fun h => c₁ (ml h inter_subset_left)) (fun h => c₂ (ml h inter_subset_right))⟩⟩
    have : (G ⊓ principal Y).NeBot := inf_principal_neBot_iff.mpr fun T ⟨X', hX', c⟩ => by
      by_contra h; exact c (mr (hcu X' hX') fun b hb hb' => h ⟨b, hb', hb⟩)
    let v := Ultrafilter.of (G ⊓ principal Y)
    have hv := Ultrafilter.of_le (G ⊓ principal Y)
    refine ⟨u, v, hu (mem_inf_of_right (mem_principal_self _)),
      hv (mem_inf_of_right (mem_principal_self _)), fun X' hX' Y' hY' => ?_⟩
    by_contra h
    exact (Ultrafilter.compl_mem_iff_notMem.mp <| hv <| mem_inf_of_left <| show ∃ X' ∈ (u : Filter A), ¬ f.contact X' Y'ᶜᶜ from ⟨X', hX', by simpa using h⟩) hY'
  constructor
  · intro heq R hR
    have hRi : R ∈ inner f := heq.symm ▸ (iInf_le (fun R : {R // Majorizes f R} => principal R.1) ⟨R, hR⟩) (mem_principal_self R)
    have hC : IsCompact {p : Ultrafilter A × Ultrafilter B | Linked f p.1 p.2} := by
      refine IsClosed.isCompact ?_
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      rintro ⟨u, v⟩ h
      simp only [mem_compl_iff, mem_ofPred_eq, Linked, not_forall] at h
      rcases h with ⟨X, hX, Y, hY, nc⟩
      exact ⟨{u' | X ∈ u'} ×ˢ {v' | Y ∈ v'}, fun ⟨u', v'⟩ ⟨a, b⟩ l => nc (l X a Y b),
        (ultrafilter_isOpen_basic X).prod (ultrafilter_isOpen_basic Y), hX, hY⟩
    let U : {q : Set A × Set B // q.1 ×ˢ q.2 ⊆ R} → Set (Ultrafilter A × Ultrafilter B) :=
      fun q => {u | q.1.1 ∈ u} ×ˢ {v | q.1.2 ∈ v}
    rcases hC.elim_finite_subcover U (fun q => (ultrafilter_isOpen_basic _).prod (ultrafilter_isOpen_basic _))
      (fun ⟨u, v⟩ hl => by
        rcases mem_prod_iff.mp (mem_iSup.mp hRi ⟨(u, v), hl⟩) with ⟨X, hX, Y, hY, sub⟩
        exact mem_iUnion.mpr ⟨⟨(X, Y), sub⟩, hX, hY⟩) with ⟨t, ht⟩
    refine ⟨t.image Subtype.val, fun ⟨a, b⟩ ⟨i, hi, ha, hb⟩ => ?_, fun X Y hXY => ?_⟩
    · rcases Finset.mem_image.mp hi with ⟨q, _, rfl⟩; exact q.2 ⟨ha, hb⟩
    · rcases ext hXY with ⟨u, v, hX, hY, hl⟩
      have hm : (u, v) ∈ ⋃ q ∈ t, U q := ht hl
      rcases mem_iUnion₂.mp hm with ⟨q, hqt, hqu, hqv⟩
      rcases Filter.nonempty_of_mem (inter_mem (show X ∈ (u : Filter A) from hX) hqu) with ⟨a, ha1, ha2⟩
      rcases Filter.nonempty_of_mem (inter_mem (show Y ∈ (v : Filter B) from hY) hqv) with ⟨b, hb1, hb2⟩
      exact ⟨a, ha1, b, hb1, q.1, Finset.mem_image_of_mem _ hqt, ha2, hb2⟩
  · intro h
    refine le_antisymm (iSup_le fun ⟨⟨u, v⟩, hl⟩ => le_iInf fun ⟨R, hR⟩ => le_principal_iff.mpr ?_) fun S hS => ?_
    · rcases h R hR with ⟨s, hsR, hsM⟩
      have : ∃ i ∈ s, i.1 ∈ (u : Filter A) ∧ i.2 ∈ (v : Filter B) := by
        by_contra hn; push Not at hn
        have hX : (⋂ i ∈ s.filter (·.1 ∉ (u : Filter A)), i.1ᶜ) ∈ (u : Filter A) :=
          (biInter_finset_mem _).mpr fun i hi => Ultrafilter.compl_mem_iff_notMem.mpr (Finset.mem_filter.mp hi).2
        have hY : (⋂ i ∈ s.filter (·.1 ∈ (u : Filter A)), i.2ᶜ) ∈ (v : Filter B) :=
          (biInter_finset_mem _).mpr fun i hi => by
            rcases Finset.mem_filter.mp hi with ⟨h1, h2⟩
            exact Ultrafilter.compl_mem_iff_notMem.mpr (hn i h1 h2)
        rcases hsM _ _ (hl _ hX _ hY) with ⟨a, ha, b, hb, i, his, ha1, hb2⟩
        by_cases hi : i.1 ∈ (u : Filter A)
        · exact (mem_iInter₂.mp hb i (Finset.mem_filter.mpr ⟨his, hi⟩)) hb2
        · exact (mem_iInter₂.mp ha i (Finset.mem_filter.mpr ⟨his, hi⟩)) ha1
      rcases this with ⟨i, his, h1, h2⟩
      exact mem_prod_iff.mpr ⟨i.1, h1, i.2, h2, fun _ ⟨a, b⟩ => hsR ⟨i, his, a, b⟩⟩
    · refine (iInf_le (fun R : {R // Majorizes f R} => principal R.1) ⟨S, fun X Y hXY => ?_⟩) (mem_principal_self S)
      rcases ext hXY with ⟨u, v, hX, hY, hl⟩
      rcases mem_prod_iff.mp (mem_iSup.mp hS ⟨(u, v), hl⟩) with ⟨X', hX', Y', hY', sub⟩
      rcases Filter.nonempty_of_mem (inter_mem (show X ∈ (u : Filter A) from hX) hX') with ⟨a, ha1, ha2⟩
      rcases Filter.nonempty_of_mem (inter_mem (show Y ∈ (v : Filter B) from hY) hY') with ⟨b, hb1, hb2⟩
      exact ⟨a, ha1, b, hb1, sub ⟨ha2, hb2⟩⟩
