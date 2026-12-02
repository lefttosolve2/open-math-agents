import OMAStatements.S_mo_229548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229548.main := by
  intro n c hc0 hc1
  classical
  refine ⟨(Finset.univ : Finset (Finset (Fin n))).image (fun s => s.map Function.Embedding.inl) ∪
    (Finset.univ : Finset (Finset (Fin n))).image (fun s => s.map Function.Embedding.inr), ?_, ?_⟩
  · intro A hA
    have hcard := Finset.card_toLeft_add_card_toRight (u := A)
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    by_cases h : A.card ≤ 2 * A.toLeft.card
    · refine ⟨A.toLeft.map Function.Embedding.inl, ?_, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
      · exact Finset.map_inl_subset_iff_subset_toLeft.2 le_rfl
      · rw [Finset.card_map]
        have : (A.card : ℝ) ≤ 2 * A.toLeft.card := by exact_mod_cast h
        nlinarith
    · refine ⟨A.toRight.map Function.Embedding.inr, ?_, ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
      · exact Finset.map_inr_subset_iff_subset_toRight.2 le_rfl
      · rw [Finset.card_map]
        have h' : A.card ≤ 2 * A.toRight.card := by omega
        have : (A.card : ℝ) ≤ 2 * A.toRight.card := by exact_mod_cast h'
        nlinarith
  · refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    simp [Finset.card_univ, pow_succ]
    omega
