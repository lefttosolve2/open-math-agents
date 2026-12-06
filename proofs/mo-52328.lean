import OMAStatements.S_mo_52328

open FirstOrder FirstOrder.Language OMA.S_mo_52328

theorem OMA.solution : type_of% @OMA.S_mo_52328.main := by
  intro L _ T _ _
  classical
  constructor
  · rintro ⟨A, hTA, hAsat, e, rfl⟩
    refine ⟨{e}, fun F W hFT => ?_⟩
    refine ⟨e, Finset.mem_singleton_self e, hFT.trans hTA, ?_⟩
    exact hAsat.mono Set.inter_subset_left
  · rintro ⟨C, hC⟩
    by_contra hnone
    have hfail : ∀ e ∈ C, ¬ (T ⊆ listed e) ∨ ¬ (listed (L := L) e).IsSatisfiable := by
      intro e _
      by_contra hok
      push_neg at hok
      exact hnone ⟨listed (L := L) e, hok.1, hok.2, e, rfl⟩
    have hwit : ∀ e : Nat.Partrec.Code,
        ∃ (Fe We : Finset L.Sentence),
          (↑Fe : L.Theory) ⊆ T ∧
          (e ∈ C → ¬ ((↑Fe : L.Theory) ⊆ listed e ∧ ((listed e : L.Theory) ∩ ↑We).IsSatisfiable)) := by
      intro e
      by_cases he : e ∈ C
      · rcases hfail e he with hnotSub | hunsat
        · rw [Set.not_subset] at hnotSub
          obtain ⟨φ, hφT, hφnot⟩ := hnotSub
          refine ⟨{φ}, ∅, ?_, fun _ h => ?_⟩
          · intro x hx
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
            rwa [hx]
          · exact hφnot (h.1 (by simp))
        · rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at hunsat
          push_neg at hunsat
          obtain ⟨We, hWeSub, hWeUnsat⟩ := hunsat
          refine ⟨∅, We, by simp, fun _ h => ?_⟩
          have hsub : (↑We : L.Theory) ⊆ (listed e : L.Theory) ∩ ↑We :=
            Set.subset_inter hWeSub (Set.Subset.refl _)
          exact hWeUnsat (h.2.mono hsub)
      · exact ⟨∅, ∅, by simp, fun h => absurd h he⟩
    choose Fe We hFeSub hFeFail using hwit
    let F : Finset L.Sentence := C.biUnion Fe
    let W : Finset L.Sentence := C.biUnion We
    have hFT : (↑F : L.Theory) ⊆ T := by
      intro φ hφ
      simp only [F, Finset.mem_coe, Finset.mem_biUnion] at hφ
      rcases hφ with ⟨e, _, hφe⟩
      exact hFeSub e hφe
    obtain ⟨e, heC, hFe_le, hW_sat⟩ := hC F W hFT
    have h1 : (↑(Fe e) : L.Theory) ⊆ listed e := fun φ hφ =>
      hFe_le (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, heC, Finset.mem_coe.mp hφ⟩))
    have h2 : ((listed e : L.Theory) ∩ ↑(We e)).IsSatisfiable := by
      refine hW_sat.mono ?_
      intro φ ⟨hφ1, hφ2⟩
      exact ⟨hφ1, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, heC, Finset.mem_coe.mp hφ2⟩)⟩
    exact hFeFail e heC ⟨h1, h2⟩
