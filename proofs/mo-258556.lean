import OMAStatements.S_mo_258556
import Mathlib

open scoped Finset symmDiff in
theorem OMA.solution : type_of% @OMA.S_mo_258556.main := by
  classical
  intro n a b c ha han hb hth
  have hth1 : (a + 1) / 2 + (b - 1) / 2 ≤ a := le_trans hth (min_le_left _ _)
  have hth2 : (a + 1) / 2 + (b - 1) / 2 ≤ c := le_trans hth (min_le_right _ _)
  let good : Finset (Finset (Fin n)) → Prop := fun G =>
    (∀ S ∈ G, #S = a) ∧ (∀ S ∈ G, ∀ U ∈ G, S ≠ U → b ≤ #(S ∆ U))
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter good) Finset.card
    ⟨∅, by simp [good]⟩
  have hF : good F := (Finset.mem_filter.mp hFmem).2
  refine ⟨F, hF.1, hF.2, ?_⟩
  intro T hT
  -- an a-set meeting T in at least min a #T points
  obtain ⟨A, hAT, hAc⟩ := Finset.exists_subset_card_eq (s := T) (n := min a #T) (min_le_right _ _)
  obtain ⟨S0, hAS0, -, hS0c⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A)
    (show #A ≤ a by rw [hAc]; exact min_le_left _ _)
    (show a ≤ #(Finset.univ : Finset (Fin n)) by simpa using han)
  have hS0T : min a #T ≤ #(S0 ∩ T) := by
    rw [← hAc]; exact Finset.card_le_card (Finset.subset_inter hAS0 hAT)
  have hS0T' : (a + 1) / 2 + (b - 1) / 2 ≤ #(S0 ∩ T) := by
    have : (a + 1) / 2 + (b - 1) / 2 ≤ min a #T := le_min hth1 (le_trans hth2 hT)
    omega
  by_contra hno
  push Not at hno
  -- every member of F is far from S0 ... otherwise we get a witness
  have hfar : ∀ S ∈ F, b ≤ #(S0 ∆ S) := by
    intro S hS
    by_contra hlt
    push Not at hlt
    have hSa := hF.1 S hS
    have h1 : #(S0 \ S) + #(S0 ∩ S) = #S0 := Finset.card_sdiff_add_card_inter S0 S
    have h2 : #(S \ S0) + #(S ∩ S0) = #S := Finset.card_sdiff_add_card_inter S S0
    have h3 : #(S0 ∆ S) = #(S0 \ S) + #(S \ S0) := by
      rw [symmDiff_def, Finset.sup_eq_union]
      exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
    have h4 : #(S0 ∩ T) ≤ #(S ∩ T) + #(S0 \ S) := by
      calc #(S0 ∩ T) ≤ #((S ∩ T) ∪ (S0 \ S)) := by
            apply Finset.card_le_card
            intro x hx
            rw [Finset.mem_inter] at hx
            by_cases hxS : x ∈ S
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxS, hx.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, hxS⟩)
        _ ≤ _ := Finset.card_union_le _ _
    have h5 := hno S hS
    rw [Finset.inter_comm S S0] at h2
    omega
  have hS0F : S0 ∉ F := by
    intro h
    have := hno S0 h
    omega
  have hgood : good (insert S0 F) := by
    refine ⟨?_, ?_⟩
    · intro S hS
      rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hS0c
      · exact hF.1 S hS
    · intro S hS U hU hSU
      rcases Finset.mem_insert.mp hS with h1 | h1 <;>
        rcases Finset.mem_insert.mp hU with h2 | h2
      · exact absurd (h1.trans h2.symm) hSU
      · rw [h1]; exact hfar U h2
      · rw [h2, symmDiff_comm]; exact hfar S h1
      · exact hF.2 S h1 U h2 hSU
  have := hFmax (insert S0 F) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
  rw [Finset.card_insert_of_notMem hS0F] at this
  omega
