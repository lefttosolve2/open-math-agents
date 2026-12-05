import OMAStatements.S_mo_258556

open Finset
open scoped Finset symmDiff

theorem OMA.solution : type_of% @OMA.S_mo_258556.main := by
  classical
  intro n a b c ha han hb h
  let good (F : Finset (Finset (Fin n))) :=
    (∀ S ∈ F, #S = a) ∧
    (∀ S ∈ F, ∀ U ∈ F, S ≠ U → b ≤ #(S ∆ U))
  have hnon : (univ.filter good).Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨F, hF, hmax⟩ := exists_max_image (univ.filter good) card hnon
  have hgood := (mem_filter.mp hF).2
  refine ⟨F, hgood.1, hgood.2, ?_⟩
  have hnear (V : Finset (Fin n)) (hV : #V = a) : ∃ S ∈ F, #(S ∆ V) < b := by
    by_contra! hfar
    have hn : V ∉ F := by
      intro hv
      have := hfar V hv
      exact this.not_gt (by simpa using hb)
    have hnew : good (insert V F) := by
      constructor
      · intro S hs
        rcases mem_insert.mp hs with rfl | hs
        · exact hV
        · exact hgood.1 _ hs
      · intro S hs U hu hne
        rcases mem_insert.mp hs with hSV | hs
        · subst S
          rcases mem_insert.mp hu with hUV | hu
          · exact (hne hUV.symm).elim
          · rw [symmDiff_comm]
            exact hfar _ hu
        · rcases mem_insert.mp hu with hUV | hu
          · subst U
            exact hfar _ hs
          · exact hgood.2 _ hs _ hu hne
    have hle := hmax (insert V F) (mem_filter.mpr ⟨mem_univ _, hnew⟩)
    simp [card_insert_of_notMem hn] at hle
  intro T hT
  let r := (a + 1) / 2 + (b - 1) / 2
  obtain ⟨R, hRT, hR⟩ := exists_subset_card_eq ((min_le_right a c).trans' h |>.trans hT)
  have haR : #R ≤ a := hR.trans_le (h.trans (min_le_left _ _))
  obtain ⟨V, hRV, hV⟩ := exists_superset_card_eq (s := R) haR
    (by simpa using han)
  obtain ⟨S, hSF, hSV⟩ := hnear V hV
  refine ⟨S, hSF, ?_⟩
  have hs := hgood.1 S hSF
  have h₁ := card_inter_add_card_sdiff V S
  have h₂ := card_inter_add_card_sdiff S V
  have hsame : #(V \ S) = #(S \ V) := card_sdiff_comm (hV.trans hs.symm)
  have h₃ : #(S ∆ V) = #(S \ V) + #(V \ S) := by
    rw [symmDiff_def, sup_eq_union, card_union_of_disjoint]
    exact disjoint_left.mpr (by aesop)
  have hlost : #(R \ S) ≤ #(V \ S) := card_le_card (sdiff_subset_sdiff_left S hRV)
  have h₄ := card_inter_add_card_sdiff R S
  have h₅ : #(R ∩ S) ≤ #(S ∩ T) := card_le_card (by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).2, hRT (mem_inter.mp hx).1⟩)
  rw [inter_comm V S] at h₁
  have hbudget : #(V \ S) ≤ (b - 1) / 2 := by omega
  omega
